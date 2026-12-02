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
def q11EdgeS003G000082P05U : Rat := ((3806481860181778003837 : Rat) / 2521476921398968002500)
def q11EdgeS003G000082P05LogArgument : Rat := ((14770871960663749203113770036318964386722569 : Rat) / 6357845865147617462201616072018840006250000)
def q11EdgeS003G000082P05AtanArgument : Rat := ((292806296937059846449 : Rat) / 40817664175000000000)
theorem q11EdgeS003G000082P05U_exact : q11EdgeS003G000082X - pinnedEdge 5 = q11EdgeS003G000082P05U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 32 - (28 : Int) * 5042953842797936005000) * (2521476921398968002500 : Int) = (3806481860181778003837 : Int) * 5042953842797936005000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G000082X - pinnedEdge 5) = N3.frac (3806481860181778003837) (2521476921398968002500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082P05U = N3.frac (3806481860181778003837) (2521476921398968002500) := rfl
  have hInt9 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3806481860181778003837 : Int) * 2521476921398968002500 = (3806481860181778003837 : Int) * 2521476921398968002500 := rfl
  have hBridge12 : (q11EdgeS003G000082X - pinnedEdge 5) = q11EdgeS003G000082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082P05LogArgument_exact : q11EdgeS003G000082P05U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082P05LogArgument := by
  have hBridge1 : q11EdgeS003G000082P05U = N3.frac (3806481860181778003837) (2521476921398968002500) := rfl
  have hInt2 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3806481860181778003837 : Int) * (3806481860181778003837 : Int) * (6357845865147617462201616072018840006250000 : Int) = (14489304151892928948338145036318964386722569 : Int) * 2521476921398968002500 * 2521476921398968002500 := rfl
  have hBridge6 : (q11EdgeS003G000082P05U * q11EdgeS003G000082P05U) = N3.frac (14489304151892928948338145036318964386722569) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05U ^ 2) = (q11EdgeS003G000082P05U * q11EdgeS003G000082P05U) := pow_two q11EdgeS003G000082P05U
  have hBridge8 : (q11EdgeS003G000082P05U ^ 2) = N3.frac (14489304151892928948338145036318964386722569) (6357845865147617462201616072018840006250000) := hBridge7.trans hBridge6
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
  have hInt20 : ((14489304151892928948338145036318964386722569 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 6357845865147617462201616072018840006250000) * (6357845865147617462201616072018840006250000 : Int) = (14770871960663749203113770036318964386722569 : Int) * 6357845865147617462201616072018840006250000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082P05U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (14770871960663749203113770036318964386722569) (6357845865147617462201616072018840006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082P05LogArgument = N3.frac (14770871960663749203113770036318964386722569) (6357845865147617462201616072018840006250000) := rfl
  have hInt23 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14770871960663749203113770036318964386722569 : Int) * 6357845865147617462201616072018840006250000 = (14770871960663749203113770036318964386722569 : Int) * 6357845865147617462201616072018840006250000 := rfl
  have hBridge26 : ((q11EdgeS003G000082P05U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082P05AtanArgument_exact : q11EdgeS003G000082P05U / q11EdgeS003G000082Y = q11EdgeS003G000082P05AtanArgument := by
  have hBridge1 : q11EdgeS003G000082P05U = N3.frac (3806481860181778003837) (2521476921398968002500) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (40817664175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3806481860181778003837 : Int) * 1008590768559587201 * (40817664175000000000 : Int) = (292806296937059846449 : Int) * 2521476921398968002500 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082P05U / q11EdgeS003G000082Y) = N3.frac (292806296937059846449) (40817664175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082P05AtanArgument = N3.frac (292806296937059846449) (40817664175000000000) := rfl
  have hInt10 : (40817664175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40817664175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (292806296937059846449 : Int) * 40817664175000000000 = (292806296937059846449 : Int) * 40817664175000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082P05U / q11EdgeS003G000082Y) = q11EdgeS003G000082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082P05LogK : Int := 1
def q11EdgeS003G000082P05LogDown : Rat := ((319305190343 : Rat) / 274877906944)
def q11EdgeS003G000082P05LogUp : Rat := ((1277220761373 : Rat) / 1099511627776)
def q11EdgeS003G000082P05LogY : Rat := ((44427283399 : Rat) / 594183097287)
theorem q11EdgeS003G000082P05LogK_exact : logRed q11EdgeS003G000082P05LogArgument = q11EdgeS003G000082P05LogK := by
  have hBridge1 : q11EdgeS003G000082P05LogArgument = N3.frac (14770871960663749203113770036318964386722569) (6357845865147617462201616072018840006250000) := rfl
  have hInt2 : (6357845865147617462201616072018840006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-2153411512697081675858306015128370308930471 : Int) * 14770871960663749203113770036318964386722569 + (5002915516878343697167200807289533699084702 : Int) * 6357845865147617462201616072018840006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082P05LogArgument.num = (14770871960663749203113770036318964386722569 : Int) ∧ q11EdgeS003G000082P05LogArgument.den = (6357845865147617462201616072018840006250000 : Nat) := N3.canonical hInt2 (-2153411512697081675858306015128370308930471) (5002915516878343697167200807289533699084702) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 143 ≤ 14770871960663749203113770036318964386722569 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (14770871960663749203113770036318964386722569 : Nat) < 2 ^ (143 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 14770871960663749203113770036318964386722569 = 143 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6357845865147617462201616072018840006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6357845865147617462201616072018840006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6357845865147617462201616072018840006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (12715691730295234924403232144037680012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14770871960663749203113770036318964386722569 : Int) * 1 * (12715691730295234924403232144037680012500000 : Int) = (14770871960663749203113770036318964386722569 : Int) * 6357845865147617462201616072018840006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082P05LogArgument / pow2z (1 : Int)) = N3.frac (14770871960663749203113770036318964386722569) (12715691730295234924403232144037680012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (12715691730295234924403232144037680012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12715691730295234924403232144037680012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (14770871960663749203113770036318964386722569 : Int) * 3 ≤ (4 : Int) * 12715691730295234924403232144037680012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6550151039189692088271618467193826889832293 rfl
  have hBridge42 : (q11EdgeS003G000082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (12715691730295234924403232144037680012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12715691730295234924403232144037680012499999 rfl
  have hInt45 : (2 : Int) * 12715691730295234924403232144037680012500000 ≤ (14770871960663749203113770036318964386722569 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18881232421400777760534845820881533135167707 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (143 : Int) - 142 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G000082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 14770871960663749203113770036318964386722569 : Int) - (Nat.log2 6357845865147617462201616072018840006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS003G000082P05LogDown_exact : rdn (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK) = q11EdgeS003G000082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogArgument = N3.frac (14770871960663749203113770036318964386722569) (6357845865147617462201616072018840006250000) := rfl
  have hInt10 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12715691730295234924403232144037680012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14770871960663749203113770036318964386722569 : Int) * 1 * (12715691730295234924403232144037680012500000 : Int) = (14770871960663749203113770036318964386722569 : Int) * 6357845865147617462201616072018840006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK) = N3.frac (14770871960663749203113770036318964386722569) (12715691730295234924403232144037680012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12715691730295234924403232144037680012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1277220761372 : Int) * 12715691730295234924403232144037680012500000 ≤ (14770871960663749203113770036318964386722569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 951499220743118607729536162148925756476544 rfl
  have hInt18 : (14770871960663749203113770036318964386722569 : Int) * 1099511627776 < ((1277220761372 : Int)+1) * 12715691730295234924403232144037680012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11764192509552116316673695981888754256023455 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK)) = N3.frac (1277220761372) 1099511627776 := root129_rdn_cert (1277220761372 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P05LogDown = N3.frac (319305190343) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277220761372 : Int) * 274877906944 = (319305190343 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK)) = q11EdgeS003G000082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P05LogUp_exact : rup (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK) = q11EdgeS003G000082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS003G000082P05LogK]
  have hBridge8 : pow2z q11EdgeS003G000082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogArgument = N3.frac (14770871960663749203113770036318964386722569) (6357845865147617462201616072018840006250000) := rfl
  have hInt10 : (6357845865147617462201616072018840006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12715691730295234924403232144037680012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14770871960663749203113770036318964386722569 : Int) * 1 * (12715691730295234924403232144037680012500000 : Int) = (14770871960663749203113770036318964386722569 : Int) * 6357845865147617462201616072018840006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK) = N3.frac (14770871960663749203113770036318964386722569) (12715691730295234924403232144037680012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (12715691730295234924403232144037680012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1277220761373 : Int)-1) * 12715691730295234924403232144037680012500000 < (14770871960663749203113770036318964386722569 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 951499220743118607729536162148925756476543 rfl
  have hInt18 : (14770871960663749203113770036318964386722569 : Int) * 1099511627776 ≤ (1277220761373 : Int) * 12715691730295234924403232144037680012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11764192509552116316673695981888754256023456 rfl
  have hBridge19 : (rup (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK)) = N3.frac (1277220761373) 1099511627776 := root129_rup_cert (1277220761373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082P05LogUp = N3.frac (1277220761373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1277220761373 : Int) * 1099511627776 = (1277220761373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082P05LogArgument / pow2z q11EdgeS003G000082P05LogK)) = q11EdgeS003G000082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082P05LogY_exact : logCoordinate q11EdgeS003G000082P05LogDown = q11EdgeS003G000082P05LogY := by
  have hBridge1 : q11EdgeS003G000082P05LogDown = N3.frac (319305190343) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((319305190343 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (44427283399 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082P05LogDown - (1 : Rat)) = N3.frac (44427283399) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((319305190343 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (594183097287 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082P05LogDown + (1 : Rat)) = N3.frac (594183097287) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44427283399 : Int) * 274877906944 * (594183097287 : Int) = (44427283399 : Int) * 274877906944 * (594183097287 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082P05LogDown - (1 : Rat)) / (q11EdgeS003G000082P05LogDown + (1 : Rat))) = N3.frac (44427283399) (594183097287) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082P05LogDown = ((q11EdgeS003G000082P05LogDown - (1 : Rat)) / (q11EdgeS003G000082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082P05LogDown = N3.frac (44427283399) (594183097287) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt23 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (44427283399 : Int) * 594183097287 = (44427283399 : Int) * 594183097287 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082P05LogDown = q11EdgeS003G000082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082P05LogH0 : Rat := ((2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428 : Rat) / 2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865)
def q11EdgeS003G000082P05LogH1 : Rat := ((2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963 : Rat) / 5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585)
def q11EdgeS003G000082P05LogH2 : Rat := ((3402129498981571677185534925506942956593730394150528443738193730411203168 : Rat) / 16942694858550217260990838385345313349258571659158374193751126006699512465)
def q11EdgeS003G000082P05LogH3 : Rat := ((1377104145534929315623623453780252567686510578135 : Rat) / 9597804474538655591219585444300838877984354244397)
def q11EdgeS003G000082P05LogH4 : Rat := ((433483681745470347033652 : Rat) / 3883589084117297574364059)
def q11EdgeS003G000082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P05LogP1 : Rat := ((1973783510215060993201 : Rat) / 353053553101572506760369)
def q11EdgeS003G000082P05LogP2 : Rat := ((3895821345196887784094963061816600568226401 : Rat) / 124646811357644877808046564211699206207589016161)
def q11EdgeS003G000082P05LogP3 : Rat := ((7689507929893474019398776923214323652797586317959780762089699601 : Rat) / 44006999632597966911664515286611203504567718595216556347405522095323409)
def q11EdgeS003G000082P05LogP4 : Rat := ((15177423953691688288732582005949158727685952600350747307183841247974602994442793412801 : Rat) / 15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921)
def q11EdgeS003G000082P05LogP5 : Rat := ((29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001 : Rat) / 5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849)
def q11EdgeS003G000082P05LogP6 : Rat := ((59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201 : Rat) / 1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281)
theorem q11EdgeS003G000082P05LogH6_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 6 0 = q11EdgeS003G000082P05LogH6 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082P05LogH5_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 5 1 = q11EdgeS003G000082P05LogH5 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973783510215060993201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 353053553101572506760369 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH6)) = q11EdgeS003G000082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 5 0 q11EdgeS003G000082P05LogH6 q11EdgeS003G000082P05LogH5 q11EdgeS003G000082P05LogH6_exact hBridge32
theorem q11EdgeS003G000082P05LogH4_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 4 2 = q11EdgeS003G000082P05LogH4 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH4 = N3.frac (433483681745470347033652) (3883589084117297574364059) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3883589084117297574364059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973783510215060993201 : Int) * (1 : Int) * (3883589084117297574364059 : Int) = (1973783510215060993201 : Int) * 353053553101572506760369 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH5) = N3.frac (1973783510215060993201) (3883589084117297574364059) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3883589084117297574364059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3883589084117297574364059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3883589084117297574364059 + (1973783510215060993201 : Int) * 9) * (3883589084117297574364059 : Int) = (433483681745470347033652 : Int) * 9 * 3883589084117297574364059 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH5)) = N3.frac (433483681745470347033652) (3883589084117297574364059) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3883589084117297574364059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3883589084117297574364059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (433483681745470347033652 : Int) * 3883589084117297574364059 = (433483681745470347033652 : Int) * 3883589084117297574364059 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH5)) = q11EdgeS003G000082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 4 1 q11EdgeS003G000082P05LogH5 q11EdgeS003G000082P05LogH4 q11EdgeS003G000082P05LogH5_exact hBridge32
theorem q11EdgeS003G000082P05LogH3_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 3 3 = q11EdgeS003G000082P05LogH3 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH3 = N3.frac (1377104145534929315623623453780252567686510578135) (9597804474538655591219585444300838877984354244397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P05LogH4 = N3.frac (433483681745470347033652) (3883589084117297574364059) := rfl
  have hInt19 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3883589084117297574364059 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1371114924934093655888512206328691268283479177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973783510215060993201 : Int) * (433483681745470347033652 : Int) * (1371114924934093655888512206328691268283479177771 : Int) = (855602942976522819301606778794471343290200052 : Int) * 353053553101572506760369 * 3883589084117297574364059 := rfl
  have hBridge23 : ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH4) = N3.frac (855602942976522819301606778794471343290200052) (1371114924934093655888512206328691268283479177771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1371114924934093655888512206328691268283479177771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9597804474538655591219585444300838877984354244397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1371114924934093655888512206328691268283479177771 + (855602942976522819301606778794471343290200052 : Int) * 7) * (9597804474538655591219585444300838877984354244397 : Int) = (1377104145534929315623623453780252567686510578135 : Int) * 7 * 1371114924934093655888512206328691268283479177771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH4)) = N3.frac (1377104145534929315623623453780252567686510578135) (9597804474538655591219585444300838877984354244397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9597804474538655591219585444300838877984354244397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9597804474538655591219585444300838877984354244397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1377104145534929315623623453780252567686510578135 : Int) * 9597804474538655591219585444300838877984354244397 = (1377104145534929315623623453780252567686510578135 : Int) * 9597804474538655591219585444300838877984354244397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH4)) = q11EdgeS003G000082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 3 2 q11EdgeS003G000082P05LogH4 q11EdgeS003G000082P05LogH3 q11EdgeS003G000082P05LogH4_exact hBridge32
theorem q11EdgeS003G000082P05LogH2_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 2 4 = q11EdgeS003G000082P05LogH2 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH2 = N3.frac (3402129498981571677185534925506942956593730394150528443738193730411203168) (16942694858550217260990838385345313349258571659158374193751126006699512465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P05LogH3 = N3.frac (1377104145534929315623623453780252567686510578135) (9597804474538655591219585444300838877984354244397) := rfl
  have hInt19 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9597804474538655591219585444300838877984354244397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3388538971710043452198167677069062669851714331831674838750225201339902493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973783510215060993201 : Int) * (1377104145534929315623623453780252567686510578135 : Int) * (3388538971710043452198167677069062669851714331831674838750225201339902493 : Int) = (2718105454305644997473449687576057348403212463770720997593705814260135 : Int) * 353053553101572506760369 * 9597804474538655591219585444300838877984354244397 := rfl
  have hBridge23 : ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH3) = N3.frac (2718105454305644997473449687576057348403212463770720997593705814260135) (3388538971710043452198167677069062669851714331831674838750225201339902493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3388538971710043452198167677069062669851714331831674838750225201339902493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16942694858550217260990838385345313349258571659158374193751126006699512465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3388538971710043452198167677069062669851714331831674838750225201339902493 + (2718105454305644997473449687576057348403212463770720997593705814260135 : Int) * 5) * (16942694858550217260990838385345313349258571659158374193751126006699512465 : Int) = (3402129498981571677185534925506942956593730394150528443738193730411203168 : Int) * 5 * 3388538971710043452198167677069062669851714331831674838750225201339902493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH3)) = N3.frac (3402129498981571677185534925506942956593730394150528443738193730411203168) (16942694858550217260990838385345313349258571659158374193751126006699512465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16942694858550217260990838385345313349258571659158374193751126006699512465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16942694858550217260990838385345313349258571659158374193751126006699512465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3402129498981571677185534925506942956593730394150528443738193730411203168 : Int) * 16942694858550217260990838385345313349258571659158374193751126006699512465 = (3402129498981571677185534925506942956593730394150528443738193730411203168 : Int) * 16942694858550217260990838385345313349258571659158374193751126006699512465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH3)) = q11EdgeS003G000082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 2 3 q11EdgeS003G000082P05LogH3 q11EdgeS003G000082P05LogH2 q11EdgeS003G000082P05LogH3_exact hBridge32
theorem q11EdgeS003G000082P05LogH1_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 1 5 = q11EdgeS003G000082P05LogH1 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH1 = N3.frac (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963) (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P05LogH2 = N3.frac (3402129498981571677185534925506942956593730394150528443738193730411203168) (16942694858550217260990838385345313349258571659158374193751126006699512465) := rfl
  have hInt19 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16942694858550217260990838385345313349258571659158374193751126006699512465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973783510215060993201 : Int) * (3402129498981571677185534925506942956593730394150528443738193730411203168 : Int) * (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) = (6715067104706053319361249369386174891665347522026412590452043390080355125138144271447477660768 : Int) * 353053553101572506760369 * 16942694858550217260990838385345313349258571659158374193751126006699512465 := rfl
  have hBridge23 : ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH2) = N3.frac (6715067104706053319361249369386174891665347522026412590452043390080355125138144271447477660768) (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 + (6715067104706053319361249369386174891665347522026412590452043390080355125138144271447477660768 : Int) * 3) * (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) = (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963 : Int) * 3 * 5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH2)) = N3.frac (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963) (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963 : Int) * 5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 = (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963 : Int) * 5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH2)) = q11EdgeS003G000082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 1 4 q11EdgeS003G000082P05LogH2 q11EdgeS003G000082P05LogH1 q11EdgeS003G000082P05LogH2_exact hBridge32
theorem q11EdgeS003G000082P05LogH0_exact : hsum (q11EdgeS003G000082P05LogY ^ 2) 0 6 = q11EdgeS003G000082P05LogH0 := by
  have hBridge1 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt2 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge6 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge8 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082P05LogH0 = N3.frac (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428) (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082P05LogH1 = N3.frac (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963) (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585) := rfl
  have hInt19 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1973783510215060993201 : Int) * (2000607940080338926977262860482456726963974875667708389347462118744610326887348259483577105493963 : Int) * (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) = (3948766962535893779878299964324136495489873411384599172490588244584478976131897318361999998163231333605926436489545563 : Int) * 353053553101572506760369 * 5981678618926898620973704833339211656216928584437045930271030226063589915286630345636388883499585 := rfl
  have hBridge23 : ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH1) = N3.frac (3948766962535893779878299964324136495489873411384599172490588244584478976131897318361999998163231333605926436489545563) (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 + (3948766962535893779878299964324136495489873411384599172490588244584478976131897318361999998163231333605926436489545563 : Int) * 1) * (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) = (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428 : Int) * 1 * 2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH1)) = N3.frac (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428) (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428 : Int) * 2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 = (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428 : Int) * 2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082P05LogY ^ 2) * q11EdgeS003G000082P05LogH1)) = q11EdgeS003G000082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 0 5 q11EdgeS003G000082P05LogH1 q11EdgeS003G000082P05LogH0 q11EdgeS003G000082P05LogH1_exact hBridge32
theorem q11EdgeS003G000082P05LogP0_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P05LogP0 := by
  have hBridge1 : q11EdgeS003G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082P05LogP1_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P05LogP1 := by
  have hBridge1 : q11EdgeS003G000082P05LogP1 = N3.frac (1973783510215060993201) (353053553101572506760369) := rfl
  have hBridge2 : q11EdgeS003G000082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt4 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge8 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge10 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1973783510215060993201 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 1 * 353053553101572506760369 := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogP0 * (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1973783510215060993201 : Int) * 353053553101572506760369 = (1973783510215060993201 : Int) * 353053553101572506760369 := rfl
  have hBridge19 : (q11EdgeS003G000082P05LogP0 * (q11EdgeS003G000082P05LogY ^ 2)) = q11EdgeS003G000082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 0 q11EdgeS003G000082P05LogP0 q11EdgeS003G000082P05LogP1 q11EdgeS003G000082P05LogP0_exact hBridge19
theorem q11EdgeS003G000082P05LogP2_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P05LogP2 := by
  have hBridge1 : q11EdgeS003G000082P05LogP2 = N3.frac (3895821345196887784094963061816600568226401) (124646811357644877808046564211699206207589016161) := rfl
  have hBridge2 : q11EdgeS003G000082P05LogP1 = N3.frac (1973783510215060993201) (353053553101572506760369) := rfl
  have hBridge3 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt4 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge8 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge10 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge9.trans hBridge8
  have hInt11 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (124646811357644877808046564211699206207589016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1973783510215060993201 : Int) * (1973783510215060993201 : Int) * (124646811357644877808046564211699206207589016161 : Int) = (3895821345196887784094963061816600568226401 : Int) * 353053553101572506760369 * 353053553101572506760369 := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogP1 * (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (3895821345196887784094963061816600568226401) (124646811357644877808046564211699206207589016161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (124646811357644877808046564211699206207589016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (124646811357644877808046564211699206207589016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3895821345196887784094963061816600568226401 : Int) * 124646811357644877808046564211699206207589016161 = (3895821345196887784094963061816600568226401 : Int) * 124646811357644877808046564211699206207589016161 := rfl
  have hBridge19 : (q11EdgeS003G000082P05LogP1 * (q11EdgeS003G000082P05LogY ^ 2)) = q11EdgeS003G000082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 1 q11EdgeS003G000082P05LogP1 q11EdgeS003G000082P05LogP2 q11EdgeS003G000082P05LogP1_exact hBridge19
theorem q11EdgeS003G000082P05LogP3_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P05LogP3 := by
  have hBridge1 : q11EdgeS003G000082P05LogP3 = N3.frac (7689507929893474019398776923214323652797586317959780762089699601) (44006999632597966911664515286611203504567718595216556347405522095323409) := rfl
  have hBridge2 : q11EdgeS003G000082P05LogP2 = N3.frac (3895821345196887784094963061816600568226401) (124646811357644877808046564211699206207589016161) := rfl
  have hBridge3 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt4 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge8 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge10 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge9.trans hBridge8
  have hInt11 : (124646811357644877808046564211699206207589016161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44006999632597966911664515286611203504567718595216556347405522095323409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3895821345196887784094963061816600568226401 : Int) * (1973783510215060993201 : Int) * (44006999632597966911664515286611203504567718595216556347405522095323409 : Int) = (7689507929893474019398776923214323652797586317959780762089699601 : Int) * 124646811357644877808046564211699206207589016161 * 353053553101572506760369 := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogP2 * (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (7689507929893474019398776923214323652797586317959780762089699601) (44006999632597966911664515286611203504567718595216556347405522095323409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44006999632597966911664515286611203504567718595216556347405522095323409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44006999632597966911664515286611203504567718595216556347405522095323409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7689507929893474019398776923214323652797586317959780762089699601 : Int) * 44006999632597966911664515286611203504567718595216556347405522095323409 = (7689507929893474019398776923214323652797586317959780762089699601 : Int) * 44006999632597966911664515286611203504567718595216556347405522095323409 := rfl
  have hBridge19 : (q11EdgeS003G000082P05LogP2 * (q11EdgeS003G000082P05LogY ^ 2)) = q11EdgeS003G000082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 2 q11EdgeS003G000082P05LogP2 q11EdgeS003G000082P05LogP3 q11EdgeS003G000082P05LogP2_exact hBridge19
theorem q11EdgeS003G000082P05LogP4_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P05LogP4 := by
  have hBridge1 : q11EdgeS003G000082P05LogP4 = N3.frac (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801) (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921) := rfl
  have hBridge2 : q11EdgeS003G000082P05LogP3 = N3.frac (7689507929893474019398776923214323652797586317959780762089699601) (44006999632597966911664515286611203504567718595216556347405522095323409) := rfl
  have hBridge3 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt4 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge8 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge10 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge9.trans hBridge8
  have hInt11 : (44006999632597966911664515286611203504567718595216556347405522095323409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7689507929893474019398776923214323652797586317959780762089699601 : Int) * (1973783510215060993201 : Int) * (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 : Int) = (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801 : Int) * 44006999632597966911664515286611203504567718595216556347405522095323409 * 353053553101572506760369 := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogP3 * (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801) (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801 : Int) * 15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 = (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801 : Int) * 15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 := rfl
  have hBridge19 : (q11EdgeS003G000082P05LogP3 * (q11EdgeS003G000082P05LogY ^ 2)) = q11EdgeS003G000082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 3 q11EdgeS003G000082P05LogP3 q11EdgeS003G000082P05LogP4 q11EdgeS003G000082P05LogP3_exact hBridge19
theorem q11EdgeS003G000082P05LogP5_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P05LogP5 := by
  have hBridge1 : q11EdgeS003G000082P05LogP5 = N3.frac (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001) (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849) := rfl
  have hBridge2 : q11EdgeS003G000082P05LogP4 = N3.frac (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801) (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921) := rfl
  have hBridge3 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt4 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge8 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge10 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge9.trans hBridge8
  have hInt11 : (15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (15177423953691688288732582005949158727685952600350747307183841247974602994442793412801 : Int) * (1973783510215060993201 : Int) * (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 : Int) = (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001 : Int) * 15536827581628308106425207359322627678485528790745573844859818768996337442302935962691919177921 * 353053553101572506760369 := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogP4 * (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001) (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001 : Int) * 5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 = (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001 : Int) * 5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 := rfl
  have hBridge19 : (q11EdgeS003G000082P05LogP4 * (q11EdgeS003G000082P05LogY ^ 2)) = q11EdgeS003G000082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 4 q11EdgeS003G000082P05LogP4 q11EdgeS003G000082P05LogP5 q11EdgeS003G000082P05LogP4_exact hBridge19
theorem q11EdgeS003G000082P05LogP6_exact : (q11EdgeS003G000082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P05LogP6 := by
  have hBridge1 : q11EdgeS003G000082P05LogP6 = N3.frac (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201) (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281) := rfl
  have hBridge2 : q11EdgeS003G000082P05LogP5 = N3.frac (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001) (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849) := rfl
  have hBridge3 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hInt4 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge8 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge10 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge9.trans hBridge8
  have hInt11 : (5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29956949127339729838074071876978500538767720667900463713743610730555625430315536726131772546443843447366001 : Int) * (1973783510215060993201 : Int) * (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 : Int) = (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201 : Int) * 5485332181620386226921750453295459394815927849066042894225170388251131427906992680359173231708430055179987733422612849 * 353053553101572506760369 := rfl
  have hBridge15 : (q11EdgeS003G000082P05LogP5 * (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201) (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201 : Int) * 1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 = (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201 : Int) * 1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 := rfl
  have hBridge19 : (q11EdgeS003G000082P05LogP5 * (q11EdgeS003G000082P05LogY ^ 2)) = q11EdgeS003G000082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05LogY ^ 2) 5 q11EdgeS003G000082P05LogP5 q11EdgeS003G000082P05LogP6 q11EdgeS003G000082P05LogP5_exact hBridge19
def q11EdgeS003G000082P05LogPositive : QI := ⟨((926852580399 : Rat) / 1099511627776), ((57928286275 : Rat) / 68719476736)⟩
theorem q11EdgeS003G000082P05LogPositive_exact : logPos q11EdgeS003G000082P05LogArgument q11EdgeS003G000082P05LogK = q11EdgeS003G000082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082P05LogArgument q11EdgeS003G000082P05LogK q11EdgeS003G000082P05LogDown q11EdgeS003G000082P05LogUp q11EdgeS003G000082P05LogY q11EdgeS003G000082P05LogH0 q11EdgeS003G000082P05LogP6 q11EdgeS003G000082P05LogPositive
    q11EdgeS003G000082P05LogDown_exact q11EdgeS003G000082P05LogUp_exact q11EdgeS003G000082P05LogY_exact q11EdgeS003G000082P05LogH0_exact q11EdgeS003G000082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P05LogDown = N3.frac (319305190343) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G000082P05LogUp = N3.frac (1277220761373) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P05LogY = N3.frac (44427283399) (594183097287) := rfl
  have hBridge7 : q11EdgeS003G000082P05LogH0 = N3.frac (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428) (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865) := rfl
  have hBridge8 : q11EdgeS003G000082P05LogP6 = N3.frac (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201) (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (319305190343 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319305190342 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (594183097287 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 594183097286 rfl
  have hInt15 : (0 : Int) * 594183097287 ≤ (44427283399 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44427283399 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G000082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (44427283399 : Int) * (2115801656886384591144752224483076003499622095301811113449181187721270078720324079256643694205908802577901203804195492428 : Int) * (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) = (93999319826565168175294652908745283886734026617375748775174513011392284807526877130258646656052204632477158556032250047297114602772 : Int) * 594183097287 * 2111852889923848697364873924518751867004132221890426514276690599476685599744192181938281694207745571244295277367705946865 := rfl
  have hBridge21 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0) = N3.frac (93999319826565168175294652908745283886734026617375748775174513011392284807526877130258646656052204632477158556032250047297114602772) (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (93999319826565168175294652908745283886734026617375748775174513011392284807526877130258646656052204632477158556032250047297114602772 : Int) * (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) = (187998639653130336350589305817490567773468053234751497550349026022784569615053754260517293312104409264954317112064500094594229205544 : Int) * 1 * 1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) = N3.frac (187998639653130336350589305817490567773468053234751497550349026022784569615053754260517293312104409264954317112064500094594229205544) (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1150704503036717520819595323836687056661993857172905864181277970480625946663134314724015983201130400750273477536856755222495140541701095918647479477684647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (44427283399 : Int) * (59128532203894620154843085751258137790815101387379221211018108033515908489674674490459671082384858272073403580805797942419559201 : Int) * (1150704503036717520819595323836687056661993857172905864181277970480625946663134314724015983201130400750273477536856755222495140541701095918647479477684647 : Int) = (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * 594183097287 * 1936616016663477594747494565878160812533113347678926540378219566538892860943286078757795559771103813638048816832527204643049334015548303381281 := rfl
  have hBridge31 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) = N3.frac (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199) (1150704503036717520819595323836687056661993857172905864181277970480625946663134314724015983201130400750273477536856755222495140541701095918647479477684647) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (594183097287 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (44427283399 : Int) * (44427283399 : Int) * (353053553101572506760369 : Int) = (1973783510215060993201 : Int) * 594183097287 * 594183097287 := rfl
  have hBridge36 : (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) = N3.frac (1973783510215060993201) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G000082P05LogY ^ 2) = (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogY) := pow_two q11EdgeS003G000082P05LogY
  have hBridge38 : (q11EdgeS003G000082P05LogY ^ 2) = N3.frac (1973783510215060993201) (353053553101572506760369) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 353053553101572506760369 - (1973783510215060993201 : Int) * 1) * (353053553101572506760369 : Int) = (351079769591357445767168 : Int) * 1 * 353053553101572506760369 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2)) = N3.frac (351079769591357445767168) (353053553101572506760369) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (1150704503036717520819595323836687056661993857172905864181277970480625946663134314724015983201130400750273477536856755222495140541701095918647479477684647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (353053553101572506760369 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1144271366892721089048947524127436810644821565520220761291466558723065973430952695133955573213886326324973011863127068887338163733726187555698412967952384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (351079769591357445767168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * 353053553101572506760369 * (1144271366892721089048947524127436810644821565520220761291466558723065973430952695133955573213886326324973011863127068887338163733726187555698412967952384 : Int) = (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * 1150704503036717520819595323836687056661993857172905864181277970480625946663134314724015983201130400750273477536856755222495140541701095918647479477684647 * (351079769591357445767168 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))) = N3.frac (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199) (1144271366892721089048947524127436810644821565520220761291466558723065973430952695133955573213886326324973011863127068887338163733726187555698412967952384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (1144271366892721089048947524127436810644821565520220761291466558723065973430952695133955573213886326324973011863127068887338163733726187555698412967952384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * (572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 : Int) = (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * 1 * 1144271366892721089048947524127436810644821565520220761291466558723065973430952695133955573213886326324973011863127068887338163733726187555698412967952384 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2)))) = N3.frac (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199) (572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS003G000082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS003G000082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G000082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1277220761373 : Int) * 274877906944 - (319305190343 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge70 : (q11EdgeS003G000082P05LogUp - q11EdgeS003G000082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1277220761372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (319305190343 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 274877906944 * (1277220761372 : Int) = (1 : Int) * 1099511627776 * (319305190343 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G000082P05LogUp - q11EdgeS003G000082P05LogDown) / q11EdgeS003G000082P05LogDown) = N3.frac (1) (1277220761372) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (73424079375616269880640799464843862016376050454214165516202437518063399961819464604428815947891039272519101594550653586937532172914097034823981498776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((187998639653130336350589305817490567773468053234751497550349026022784569615053754260517293312104409264954317112064500094594229205544 : Int) * 572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 - (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * 1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255) * (73424079375616269880640799464843862016376050454214165516202437518063399961819464604428815947891039272519101594550653586937532172914097034823981498776944640 : Int) = (11000419848817935206231757177036678114476052909147128713106831959899728220104419093934303384409922808027417688741607595732534936656187347485575003797591027 : Int) * 1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 * 572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) = N3.frac (11000419848817935206231757177036678114476052909147128713106831959899728220104419093934303384409922808027417688741607595732534936656187347485575003797591027) (73424079375616269880640799464843862016376050454214165516202437518063399961819464604428815947891039272519101594550653586937532172914097034823981498776944640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G000082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (73424079375616269880640799464843862016376050454214165516202437518063399961819464604428815947891039272519101594550653586937532172914097034823981498776944640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7002265870629908550323562571033846093785862965985695411319965125852909084493586025660401911534408499957952651457848890966180054942521766168974065664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((11000419848817935206231757177036678114476052909147128713106831959899728220104419093934303384409922808027417688741607595732534936656187347485575003797591027 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 73424079375616269880640799464843862016376050454214165516202437518063399961819464604428815947891039272519101594550653586937532172914097034823981498776944640) * (7002265870629908550323562571033846093785862965985695411319965125852909084493586025660401911534408499957952651457848890966180054942521766168974065664000000000000000000000 : Int) = (5902682633708570697856396133653020889855620425355561995442309392569160305758791796860502125134448669580085429114370672614926719883745522635741804768817920465150344229763 : Int) * 73424079375616269880640799464843862016376050454214165516202437518063399961819464604428815947891039272519101594550653586937532172914097034823981498776944640 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogK : Rat) * L2.lo)) = N3.frac (5902682633708570697856396133653020889855620425355561995442309392569160305758791796860502125134448669580085429114370672614926719883745522635741804768817920465150344229763) (7002265870629908550323562571033846093785862965985695411319965125852909084493586025660401911534408499957952651457848890966180054942521766168974065664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((187998639653130336350589305817490567773468053234751497550349026022784569615053754260517293312104409264954317112064500094594229205544 : Int) * 572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 + (2626920057189324341150671033046804108437534288546014742625813466925809856845726828900727728957437175239854548214960581970204840383485004199 : Int) * 1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255) * (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 : Int) = (33001259546455828347139307310852720360123604766604883040722676311051006536682790155392681362888021984433550292849757475199730329616679100183820294846006311 : Int) * 1254827291149454292567821103628815035247929181230530768586391144905253831001115285553858836139052071147592490435930271898094747655255 * 572135683446360544524473762063718405322410782760110380645733279361532986715476347566977786606943163162486505931563534443669081866863093777849206483976192 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) = N3.frac (33001259546455828347139307310852720360123604766604883040722676311051006536682790155392681362888021984433550292849757475199730329616679100183820294846006311) (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1277220761372 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((33001259546455828347139307310852720360123604766604883040722676311051006536682790155392681362888021984433550292849757475199730329616679100183820294846006311 : Int) * 1277220761372 + (1 : Int) * 220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920) * (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 : Int) = (33001259546628290496822992956767139800189665166592817219446170285060615948459816146519993397799366782763721542578396673137570755253117653332258467887301671 : Int) * 220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 * 1277220761372 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogUp - q11EdgeS003G000082P05LogDown) / q11EdgeS003G000082P05LogDown)) = N3.frac (33001259546628290496822992956767139800189665166592817219446170285060615948459816146519993397799366782763721542578396673137570755253117653332258467887301671) (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G000082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (21006797611889725650970687713101538281357588897957086233959895377558727253480758076981205734603225499873857954373546672898540164827565298506922196992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((33001259546628290496822992956767139800189665166592817219446170285060615948459816146519993397799366782763721542578396673137570755253117653332258467887301671 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920) * (21006797611889725650970687713101538281357588897957086233959895377558727253480758076981205734603225499873857954373546672898540164827565298506922196992000000000000000000000 : Int) = (17708047901142352268277363455870099567836841595809457389274812027492720497878560275346299146213955516538904637505355575179443860715175430863877679188853404445117622855031 : Int) * 220272238126848809641922398394531586049128151362642496548607312554190199885458393813286447843673117817557304783651960760812596518742291104471944496330833920 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogUp - q11EdgeS003G000082P05LogDown) / q11EdgeS003G000082P05LogDown)) + ((q11EdgeS003G000082P05LogK : Rat) * L2.hi)) = N3.frac (17708047901142352268277363455870099567836841595809457389274812027492720497878560275346299146213955516538904637505355575179443860715175430863877679188853404445117622855031) (21006797611889725650970687713101538281357588897957086233959895377558727253480758076981205734603225499873857954373546672898540164827565298506922196992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7002265870629908550323562571033846093785862965985695411319965125852909084493586025660401911534408499957952651457848890966180054942521766168974065664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (926852580399 : Int) * 7002265870629908550323562571033846093785862965985695411319965125852909084493586025660401911534408499957952651457848890966180054942521766168974065664000000000000000000000 ≤ (5902682633708570697856396133653020889855620425355561995442309392569160305758791796860502125134448669580085429114370672614926719883745522635741804768817920465150344229763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 856288189675071472650866594031570534234114679692941800871675758706109340936078226186259880130006553910046546849680050809532475039812263426525778060758064633445076697088 rfl
  have hInt114 : (5902682633708570697856396133653020889855620425355561995442309392569160305758791796860502125134448669580085429114370672614926719883745522635741804768817920465150344229763 : Int) * 1099511627776 < ((926852580399 : Int)+1) * 7002265870629908550323562571033846093785862965985695411319965125852909084493586025660401911534408499957952651457848890966180054942521766168974065664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6145977680954837077672695977002275559551748286292753610448289367146799743557507799474142031404401946047906104608168840156647579902709502742448287603241935366554923302911 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogK : Rat) * L2.lo))) = N3.frac (926852580399) 1099511627776 := root129_rdn_cert (926852580399 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (21006797611889725650970687713101538281357588897957086233959895377558727253480758076981205734603225499873857954373546672898540164827565298506922196992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((926852580400 : Int)-1) * 21006797611889725650970687713101538281357588897957086233959895377558727253480758076981205734603225499873857954373546672898540164827565298506922196992000000000000000000000 < (17708047901142352268277363455870099567836841595809457389274812027492720497878560275346299146213955516538904637505355575179443860715175430863877679188853404445117622855031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20864930148887794817544962666918891278561878903769801974565266562170184972648517007849338570784033601235387061753910098780679688734756678723930076682551561118795280941055 rfl
  have hInt118 : (17708047901142352268277363455870099567836841595809457389274812027492720497878560275346299146213955516538904637505355575179443860715175430863877679188853404445117622855031 : Int) * 1099511627776 ≤ (926852580400 : Int) * 21006797611889725650970687713101538281357588897957086233959895377558727253480758076981205734603225499873857954373546672898540164827565298506922196992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 141867463001930833425725046182647002795709994187284259394628815388542280832241069131867163819191898638470892619636574117860476092808619782992120309448438881204719058944 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogUp - q11EdgeS003G000082P05LogDown) / q11EdgeS003G000082P05LogDown)) + ((q11EdgeS003G000082P05LogK : Rat) * L2.hi))) = N3.frac (926852580400) 1099511627776 := root129_rup_cert (926852580400 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G000082P05LogPositive.lo = N3.frac (926852580399) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G000082P05LogPositive.hi = N3.frac (57928286275) (68719476736) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (926852580399 : Int) * 1099511627776 = (926852580399 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogK : Rat) * L2.lo))) = q11EdgeS003G000082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (926852580400 : Int) * 68719476736 = (57928286275 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082P05LogY * q11EdgeS003G000082P05LogP6) / ((1 : Rat) - (q11EdgeS003G000082P05LogY ^ 2))))) + ((q11EdgeS003G000082P05LogUp - q11EdgeS003G000082P05LogDown) / q11EdgeS003G000082P05LogDown)) + ((q11EdgeS003G000082P05LogK : Rat) * L2.hi))) = q11EdgeS003G000082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G000082P05LogValue : QI := ⟨((926852580399 : Rat) / 1099511627776), ((57928286275 : Rat) / 68719476736)⟩
theorem q11EdgeS003G000082P05LogValue_exact : logI q11EdgeS003G000082P05LogArgument = q11EdgeS003G000082P05LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082P05LogArgument q11EdgeS003G000082P05LogK q11EdgeS003G000082P05LogPositive q11EdgeS003G000082P05LogValue q11EdgeS003G000082P05LogK_exact q11EdgeS003G000082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P05LogArgument = N3.frac (14770871960663749203113770036318964386722569) (6357845865147617462201616072018840006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6357845865147617462201616072018840006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6357845865147617462201616072018840006249999 rfl
  have hInt7 : (0 : Int) * 6357845865147617462201616072018840006250000 < (14770871960663749203113770036318964386722569 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14770871960663749203113770036318964386722568 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P05LogPositive.lo = N3.frac (926852580399) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082P05LogPositive.hi = N3.frac (57928286275) (68719476736) := rfl
  have hBridge11 : q11EdgeS003G000082P05LogValue.lo = N3.frac (926852580399) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082P05LogValue.hi = N3.frac (57928286275) (68719476736) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (926852580399 : Int) * 1099511627776 = (926852580399 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082P05LogPositive.lo = q11EdgeS003G000082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (57928286275 : Int) * 68719476736 = (57928286275 : Int) * 68719476736 := rfl
  have hBridge20 : q11EdgeS003G000082P05LogPositive.hi = q11EdgeS003G000082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082P05AtanMagnitude : Rat := ((292806296937059846449 : Rat) / 40817664175000000000)
def q11EdgeS003G000082P05AtanReduced : Rat := ((40817664175000000000 : Rat) / 292806296937059846449)
def q11EdgeS003G000082P05AtanRatio : Rat := ((-129535640237059846449 : Rat) / 1212042851923239385796)
def q11EdgeS003G000082P05AtanDown : Rat := ((-7344312457 : Rat) / 68719476736)
def q11EdgeS003G000082P05AtanUp : Rat := ((-117508999311 : Rat) / 1099511627776)
def q11EdgeS003G000082P05AtanIndex : Nat := 1
theorem q11EdgeS003G000082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082P05AtanArgument = q11EdgeS003G000082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082P05AtanArgument = N3.frac (292806296937059846449) (40817664175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40817664175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40817664174999999999 rfl
  have hInt5 : (0 : Int) * 40817664175000000000 ≤ (292806296937059846449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292806296937059846449 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082P05AtanMagnitude = N3.frac (292806296937059846449) (40817664175000000000) := rfl
  have hInt8 : (40817664175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (40817664175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (292806296937059846449 : Int) * 40817664175000000000 = (292806296937059846449 : Int) * 40817664175000000000 := rfl
  have hBridge11 : q11EdgeS003G000082P05AtanArgument = q11EdgeS003G000082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082P05AtanMagnitude = q11EdgeS003G000082P05AtanReduced := by
  have hBridge1 : q11EdgeS003G000082P05AtanMagnitude = N3.frac (292806296937059846449) (40817664175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (40817664175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40817664174999999999 rfl
  have hInt5 : (1 : Int) * 40817664175000000000 < (292806296937059846449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251988632762059846448 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (40817664175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 40817664175000000000 * (292806296937059846449 : Int) = (40817664175000000000 : Int) * 1 * (292806296937059846449 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082P05AtanMagnitude) = N3.frac (40817664175000000000) (292806296937059846449) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082P05AtanReduced = N3.frac (40817664175000000000) (292806296937059846449) := rfl
  have hInt14 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (40817664175000000000 : Int) * 292806296937059846449 = (40817664175000000000 : Int) * 292806296937059846449 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082P05AtanMagnitude) = q11EdgeS003G000082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082P05AtanIndex_exact : atIdx q11EdgeS003G000082P05AtanReduced = q11EdgeS003G000082P05AtanIndex := by
  have hBridge1 : q11EdgeS003G000082P05AtanReduced = N3.frac (40817664175000000000) (292806296937059846449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (292806296937059846449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292806296937059846448 rfl
  have hInt12 : (1 : Int) * 292806296937059846449 ≤ (40817664175000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33735016462940153551 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G000082P05AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (292806296937059846449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292806296937059846448 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (40817664175000000000 : Int) * 8 < (3 : Int) * 292806296937059846449 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 551877577411179539346 rfl
  have hBridge25 : q11EdgeS003G000082P05AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G000082P05AtanIndex]
theorem q11EdgeS003G000082P05AtanRatio_exact : (q11EdgeS003G000082P05AtanReduced - (q11EdgeS003G000082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082P05AtanReduced * ((q11EdgeS003G000082P05AtanIndex : Rat) / 4)) = q11EdgeS003G000082P05AtanRatio := by
  have hBridge1 : q11EdgeS003G000082P05AtanReduced = N3.frac (40817664175000000000) (292806296937059846449) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G000082P05AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G000082P05AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G000082P05AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1171225187748239385796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((40817664175000000000 : Int) * 4 - (1 : Int) * 292806296937059846449) * (1171225187748239385796 : Int) = (-129535640237059846449 : Int) * 292806296937059846449 * 4 := rfl
  have hBridge16 : (q11EdgeS003G000082P05AtanReduced - ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (-129535640237059846449) (1171225187748239385796) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40817664175000000000 : Int) * (1 : Int) * (292806296937059846449 : Int) = (10204416043750000000 : Int) * 292806296937059846449 * 4 := rfl
  have hBridge22 : (q11EdgeS003G000082P05AtanReduced * ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (10204416043750000000) (292806296937059846449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 292806296937059846449 + (10204416043750000000 : Int) * 1) * (292806296937059846449 : Int) = (303010712980809846449 : Int) * 1 * 292806296937059846449 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082P05AtanReduced * ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (303010712980809846449) (292806296937059846449) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1171225187748239385796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (292806296937059846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1212042851923239385796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (303010712980809846449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-129535640237059846449 : Int) * 292806296937059846449 * (1212042851923239385796 : Int) = (-129535640237059846449 : Int) * 1171225187748239385796 * (303010712980809846449 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082P05AtanReduced - ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P05AtanReduced * ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-129535640237059846449) (1212042851923239385796) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082P05AtanRatio = N3.frac (-129535640237059846449) (1212042851923239385796) := rfl
  have hInt35 : (1212042851923239385796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1212042851923239385796 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-129535640237059846449 : Int) * 1212042851923239385796 = (-129535640237059846449 : Int) * 1212042851923239385796 := rfl
  have hBridge38 : ((q11EdgeS003G000082P05AtanReduced - ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082P05AtanReduced * ((q11EdgeS003G000082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082P05AtanDown_exact : rdn q11EdgeS003G000082P05AtanRatio = q11EdgeS003G000082P05AtanDown := by
  have hBridge1 : q11EdgeS003G000082P05AtanRatio = N3.frac (-129535640237059846449) (1212042851923239385796) := rfl
  have hInt2 : 0 < (1212042851923239385796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-117508999312 : Int) * 1212042851923239385796 ≤ (-129535640237059846449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 706460572844863204928 rfl
  have hInt4 : (-129535640237059846449 : Int) * 1099511627776 < ((-117508999312 : Int)+1) * 1212042851923239385796 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505582279078376180867 rfl
  have hBridge5 : (rdn q11EdgeS003G000082P05AtanRatio) = N3.frac (-117508999312) 1099511627776 := root129_rdn_cert (-117508999312 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117508999312 : Int) * 68719476736 = (-7344312457 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082P05AtanRatio) = q11EdgeS003G000082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082P05AtanUp_exact : rup q11EdgeS003G000082P05AtanRatio = q11EdgeS003G000082P05AtanUp := by
  have hBridge1 : q11EdgeS003G000082P05AtanRatio = N3.frac (-129535640237059846449) (1212042851923239385796) := rfl
  have hInt2 : 0 < (1212042851923239385796 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-117508999311 : Int)-1) * 1212042851923239385796 < (-129535640237059846449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 706460572844863204927 rfl
  have hInt4 : (-129535640237059846449 : Int) * 1099511627776 ≤ (-117508999311 : Int) * 1212042851923239385796 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505582279078376180868 rfl
  have hBridge5 : (rup q11EdgeS003G000082P05AtanRatio) = N3.frac (-117508999311) 1099511627776 := root129_rup_cert (-117508999311 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082P05AtanUp = N3.frac (-117508999311) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-117508999311 : Int) * 1099511627776 = (-117508999311 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082P05AtanRatio) = q11EdgeS003G000082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082P05AtanH0 : Rat := ((8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS003G000082P05AtanH1 : Rat := ((570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS003G000082P05AtanH2 : Rat := ((72391233594259463604232556568833937360785364146872995416857380971893 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS003G000082P05AtanH3 : Rat := ((2188343675560198920044265367033213481756155039 : Rat) / (693 * 2 ^ 144))
def q11EdgeS003G000082P05AtanH4 : Rat := ((51460580982371688959015 : Rat) / (99 * 2 ^ 72))
def q11EdgeS003G000082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082P05AtanP1 : Rat := ((53938925466045376849 : Rat) / (1 * 2 ^ 72))
def q11EdgeS003G000082P05AtanP2 : Rat := ((2909407680431598474108187932326425168801 : Rat) / (1 * 2 ^ 144))
def q11EdgeS003G000082P05AtanP3 : Rat := ((156930324025139956559155264600863936815652405999860482488049 : Rat) / (1 * 2 ^ 216))
def q11EdgeS003G000082P05AtanP4 : Rat := ((8464653050954374230679563485240159475116156957520475171385215609890761343777601 : Rat) / (1 * 2 ^ 288))
def q11EdgeS003G000082P05AtanP5 : Rat := ((456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249 : Rat) / (1 * 2 ^ 360))
def q11EdgeS003G000082P05AtanP6 : Rat := ((24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS003G000082P05AtanH6_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 6 0 = q11EdgeS003G000082P05AtanH6 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082P05AtanH5_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 5 1 = q11EdgeS003G000082P05AtanH5 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-53938925466045376849 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH6)) = q11EdgeS003G000082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P05AtanDown ^ 2) 5 0 q11EdgeS003G000082P05AtanH6 q11EdgeS003G000082P05AtanH5 q11EdgeS003G000082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e53df1a33424b258 : q11EdgeS003G000082P05AtanH4 = N3.frac (51460580982371688959015) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanH4_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 4 2 = q11EdgeS003G000082P05AtanH4 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH4 = N3.frac (51460580982371688959015) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e53df1a33424b258
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-53938925466045376849 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-53938925466045376849 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH5) = N3.frac (-53938925466045376849) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-53938925466045376849 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51460580982371688959015 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH5)) = N3.frac (51460580982371688959015) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51460580982371688959015 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51460580982371688959015 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH5)) = q11EdgeS003G000082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P05AtanDown ^ 2) 4 1 q11EdgeS003G000082P05AtanH5 q11EdgeS003G000082P05AtanH4 q11EdgeS003G000082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f3939a5f04526e39 : q11EdgeS003G000082P05AtanH3 = N3.frac (2188343675560198920044265367033213481756155039) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanH3_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 3 3 = q11EdgeS003G000082P05AtanH3 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH3 = N3.frac (2188343675560198920044265367033213481756155039) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f3939a5f04526e39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P05AtanH4 = N3.frac (51460580982371688959015) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_e53df1a33424b258
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-53938925466045376849 : Int) * (51460580982371688959015 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2775728442047538709681534565567758190843735 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH4) = N3.frac (-2775728442047538709681534565567758190843735) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2775728442047538709681534565567758190843735 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2188343675560198920044265367033213481756155039 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH4)) = N3.frac (2188343675560198920044265367033213481756155039) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2188343675560198920044265367033213481756155039 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2188343675560198920044265367033213481756155039 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH4)) = q11EdgeS003G000082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P05AtanDown ^ 2) 3 2 q11EdgeS003G000082P05AtanH4 q11EdgeS003G000082P05AtanH3 q11EdgeS003G000082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2b098a7bf22aab3f : q11EdgeS003G000082P05AtanH2 = N3.frac (72391233594259463604232556568833937360785364146872995416857380971893) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanH2_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 2 4 = q11EdgeS003G000082P05AtanH2 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH2 = N3.frac (72391233594259463604232556568833937360785364146872995416857380971893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2b098a7bf22aab3f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P05AtanH3 = N3.frac (2188343675560198920044265367033213481756155039) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_f3939a5f04526e39
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-53938925466045376849 : Int) * (2188343675560198920044265367033213481756155039 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-118036906410133355484927323189934447241787393141507736476025292111 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH3) = N3.frac (-118036906410133355484927323189934447241787393141507736476025292111) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-118036906410133355484927323189934447241787393141507736476025292111 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72391233594259463604232556568833937360785364146872995416857380971893 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH3)) = N3.frac (72391233594259463604232556568833937360785364146872995416857380971893) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72391233594259463604232556568833937360785364146872995416857380971893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72391233594259463604232556568833937360785364146872995416857380971893 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH3)) = q11EdgeS003G000082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P05AtanDown ^ 2) 2 3 q11EdgeS003G000082P05AtanH3 q11EdgeS003G000082P05AtanH2 q11EdgeS003G000082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a77bd8c58df4bfbd : q11EdgeS003G000082P05AtanH1 = N3.frac (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanH1_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 1 5 = q11EdgeS003G000082P05AtanH1 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH1 = N3.frac (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a77bd8c58df4bfbd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P05AtanH2 = N3.frac (72391233594259463604232556568833937360785364146872995416857380971893) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_2b098a7bf22aab3f
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53938925466045376849 : Int) * (72391233594259463604232556568833937360785364146872995416857380971893 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3904705353235841378889570029843752702315022443623546992748332541930111597358035061905157 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH2) = N3.frac (-3904705353235841378889570029843752702315022443623546992748332541930111597358035061905157) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3904705353235841378889570029843752702315022443623546992748332541930111597358035061905157 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH2)) = N3.frac (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH2)) = q11EdgeS003G000082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P05AtanDown ^ 2) 1 4 q11EdgeS003G000082P05AtanH2 q11EdgeS003G000082P05AtanH1 q11EdgeS003G000082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_61c44c92b8eef1e9 : q11EdgeS003G000082P05AtanH0 = N3.frac (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanH0_exact : hsum (-q11EdgeS003G000082P05AtanDown ^ 2) 0 6 = q11EdgeS003G000082P05AtanH0 := by
  have hBridge1 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge8 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (-53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082P05AtanH0 = N3.frac (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_61c44c92b8eef1e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082P05AtanH1 = N3.frac (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_a77bd8c58df4bfbd
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-53938925466045376849 : Int) * (570503632700067730310576926579734317613711831727313066650987560769669107452118013678774523 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-30772352922317081295568980309931719436148666161732348980653311969849476378588462302524206996153584404035218027 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH1) = N3.frac (-30772352922317081295568980309931719436148666161732348980653311969849476378588462302524206996153584404035218027) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-30772352922317081295568980309931719436148666161732348980653311969849476378588462302524206996153584404035218027 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH1)) = N3.frac (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082P05AtanDown ^ 2)) * q11EdgeS003G000082P05AtanH1)) = q11EdgeS003G000082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082P05AtanDown ^ 2) 0 5 q11EdgeS003G000082P05AtanH1 q11EdgeS003G000082P05AtanH0 q11EdgeS003G000082P05AtanH1_exact hBridge33
theorem q11EdgeS003G000082P05AtanP0_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082P05AtanP0 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ace211a8ff842044 : q11EdgeS003G000082P05AtanP1 = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanP1_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082P05AtanP1 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP1 = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ace211a8ff842044
  have hBridge2 : q11EdgeS003G000082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge10 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (53938925466045376849 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05AtanP0 * (q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (53938925466045376849 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (53938925466045376849 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P05AtanP0 * (q11EdgeS003G000082P05AtanDown ^ 2)) = q11EdgeS003G000082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05AtanDown ^ 2) 0 q11EdgeS003G000082P05AtanP0 q11EdgeS003G000082P05AtanP1 q11EdgeS003G000082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_2323727e6b292495 : q11EdgeS003G000082P05AtanP2 = N3.frac (2909407680431598474108187932326425168801) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanP2_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082P05AtanP2 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP2 = N3.frac (2909407680431598474108187932326425168801) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2323727e6b292495
  have hBridge2 : q11EdgeS003G000082P05AtanP1 = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_ace211a8ff842044
  have hBridge3 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge10 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (53938925466045376849 : Int) * (53938925466045376849 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2909407680431598474108187932326425168801 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05AtanP1 * (q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (2909407680431598474108187932326425168801) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2909407680431598474108187932326425168801 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2909407680431598474108187932326425168801 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P05AtanP1 * (q11EdgeS003G000082P05AtanDown ^ 2)) = q11EdgeS003G000082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05AtanDown ^ 2) 1 q11EdgeS003G000082P05AtanP1 q11EdgeS003G000082P05AtanP2 q11EdgeS003G000082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f8484447d263fad7 : q11EdgeS003G000082P05AtanP3 = N3.frac (156930324025139956559155264600863936815652405999860482488049) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanP3_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082P05AtanP3 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP3 = N3.frac (156930324025139956559155264600863936815652405999860482488049) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f8484447d263fad7
  have hBridge2 : q11EdgeS003G000082P05AtanP2 = N3.frac (2909407680431598474108187932326425168801) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_2323727e6b292495
  have hBridge3 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge10 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2909407680431598474108187932326425168801 : Int) * (53938925466045376849 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (156930324025139956559155264600863936815652405999860482488049 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05AtanP2 * (q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (156930324025139956559155264600863936815652405999860482488049) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (156930324025139956559155264600863936815652405999860482488049 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (156930324025139956559155264600863936815652405999860482488049 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P05AtanP2 * (q11EdgeS003G000082P05AtanDown ^ 2)) = q11EdgeS003G000082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05AtanDown ^ 2) 2 q11EdgeS003G000082P05AtanP2 q11EdgeS003G000082P05AtanP3 q11EdgeS003G000082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_01058920f6ac8cda : q11EdgeS003G000082P05AtanP4 = N3.frac (8464653050954374230679563485240159475116156957520475171385215609890761343777601) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanP4_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082P05AtanP4 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP4 = N3.frac (8464653050954374230679563485240159475116156957520475171385215609890761343777601) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_01058920f6ac8cda
  have hBridge2 : q11EdgeS003G000082P05AtanP3 = N3.frac (156930324025139956559155264600863936815652405999860482488049) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_f8484447d263fad7
  have hBridge3 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge10 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (156930324025139956559155264600863936815652405999860482488049 : Int) * (53938925466045376849 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (8464653050954374230679563485240159475116156957520475171385215609890761343777601 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05AtanP3 * (q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (8464653050954374230679563485240159475116156957520475171385215609890761343777601) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8464653050954374230679563485240159475116156957520475171385215609890761343777601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (8464653050954374230679563485240159475116156957520475171385215609890761343777601 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P05AtanP3 * (q11EdgeS003G000082P05AtanDown ^ 2)) = q11EdgeS003G000082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05AtanDown ^ 2) 3 q11EdgeS003G000082P05AtanP3 q11EdgeS003G000082P05AtanP4 q11EdgeS003G000082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6fbbfc233269379f : q11EdgeS003G000082P05AtanP5 = N3.frac (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanP5_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082P05AtanP5 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP5 = N3.frac (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6fbbfc233269379f
  have hBridge2 : q11EdgeS003G000082P05AtanP4 = N3.frac (8464653050954374230679563485240159475116156957520475171385215609890761343777601) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_01058920f6ac8cda
  have hBridge3 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge10 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8464653050954374230679563485240159475116156957520475171385215609890761343777601 : Int) * (53938925466045376849 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05AtanP4 * (q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P05AtanP4 * (q11EdgeS003G000082P05AtanDown ^ 2)) = q11EdgeS003G000082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05AtanDown ^ 2) 4 q11EdgeS003G000082P05AtanP4 q11EdgeS003G000082P05AtanP5 q11EdgeS003G000082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cb29267b6c7b7a03 : q11EdgeS003G000082P05AtanP6 = N3.frac (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanP6_exact : (q11EdgeS003G000082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082P05AtanP6 := by
  have hBridge1 : q11EdgeS003G000082P05AtanP6 = N3.frac (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cb29267b6c7b7a03
  have hBridge2 : q11EdgeS003G000082P05AtanP5 = N3.frac (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6fbbfc233269379f
  have hBridge3 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-7344312457 : Int) * (-7344312457 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (53938925466045376849 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082P05AtanDown ^ 2) = (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanDown) := pow_two q11EdgeS003G000082P05AtanDown
  have hBridge10 : (q11EdgeS003G000082P05AtanDown ^ 2) = N3.frac (53938925466045376849) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (456574290011361591078626611305139190757899728269292503549972426772497704573576479203278699290159249 : Int) * (53938925466045376849 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082P05AtanP5 * (q11EdgeS003G000082P05AtanDown ^ 2)) = N3.frac (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082P05AtanP5 * (q11EdgeS003G000082P05AtanDown ^ 2)) = q11EdgeS003G000082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082P05AtanDown ^ 2) 5 q11EdgeS003G000082P05AtanP5 q11EdgeS003G000082P05AtanP6 q11EdgeS003G000082P05AtanP5_exact hBridge19
def q11EdgeS003G000082P05AtanSeries : QI := ⟨((-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473 : Rat) / (45045 * 2 ^ 468)), ((-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS003G000082P05AtanShifted : QI := ⟨((453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119 : Rat) / (4295825958251953125 * 2 ^ 468)), ((453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G000082P05AtanPositive : QI := ⟨((4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687 : Rat) / (4295825958251953125 * 2 ^ 468)), ((4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601 : Rat) / (4295825958251953125 * 2 ^ 468))⟩
def q11EdgeS003G000082P05AtanValue : QI := ⟨((1574816581739 : Rat) / 1099511627776), ((1574816581741 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_a9033980f4bdb530 : q11EdgeS003G000082P05AtanSeries.lo = N3.frac (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cf0fde80a4c88dbf : q11EdgeS003G000082P05AtanSeries.hi = N3.frac (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanSeries_exact : atser q11EdgeS003G000082P05AtanRatio = q11EdgeS003G000082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082P05AtanRatio q11EdgeS003G000082P05AtanDown q11EdgeS003G000082P05AtanUp q11EdgeS003G000082P05AtanH0 q11EdgeS003G000082P05AtanP6 q11EdgeS003G000082P05AtanSeries
    q11EdgeS003G000082P05AtanDown_exact q11EdgeS003G000082P05AtanUp_exact q11EdgeS003G000082P05AtanH0_exact q11EdgeS003G000082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P05AtanDown = N3.frac (-7344312457) (68719476736) := rfl
  have hBridge5 : q11EdgeS003G000082P05AtanUp = N3.frac (-117508999311) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082P05AtanH0 = N3.frac (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_61c44c92b8eef1e9
  have hBridge7 : q11EdgeS003G000082P05AtanP6 = N3.frac (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_cb29267b6c7b7a03
  have hInt8 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-7344312457 : Int) * 1 < (0 : Int) * 68719476736 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7344312456 rfl
  have hBridge11 : q11EdgeS003G000082P05AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-7344312457 : Int) * (8106927696389015053341481287565121080420591365805596003020109904389254795643529794299192822407069971601619473813 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (-59539810068588157174216360495096917949646247967192682565290002792315082972591765199722209430649232717304410142898601188541 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanH0) = N3.frac (-59539810068588157174216360495096917949646247967192682565290002792315082972591765199722209430649232717304410142898601188541) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G000082P05AtanDown) = N3.frac (7344312457) (68719476736) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-7344312457) (68719476736))
  have hInt18 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (7344312457 : Int) * (24627126598635419056980339096034830379914484487802024937061319851307315688414048210489630613124085656924140997427826401 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) = N3.frac (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) / (13 : Rat)) = N3.frac (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-59539810068588157174216360495096917949646247967192682565290002792315082972591765199722209430649232717304410142898601188541 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanH0) - (((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) / (13 : Rat))) = N3.frac (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-59539810068588157174216360495096917949646247967192682565290002792315082972591765199722209430649232717304410142898601188541 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (180869312658474147381595897227092724065087991018497676295084092356817706345650824846097552181295769976882997031433590395297777257 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3655194445035602777410027472230513599099258101173586310530448139248223082143553954573906862988646993285506312421859670627609725142273121110752463 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanH0) + (((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) / (13 : Rat))) = N3.frac (-3655194445035602777410027472230513599099258101173586310530448139248223082143553954573906862988646993285506312421859670627609725142273121110752463) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-117508999311 : Int) * 68719476736 - (-7344312457 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge44 : (q11EdgeS003G000082P05AtanUp - q11EdgeS003G000082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3655194445035602777410027472230513599099258101173586310530448139248223082143553954573906862988646993285506312421859670627609725142273121110752463 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanH0) + (((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P05AtanUp - q11EdgeS003G000082P05AtanDown)) = N3.frac (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G000082P05AtanSeries.lo = N3.frac (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9033980f4bdb530
  have hBridge53 : q11EdgeS003G000082P05AtanSeries.hi = N3.frac (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cf0fde80a4c88dbf
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanH0) - (((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) / (13 : Rat))) = q11EdgeS003G000082P05AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G000082P05AtanDown * q11EdgeS003G000082P05AtanH0) + (((-q11EdgeS003G000082P05AtanDown) * q11EdgeS003G000082P05AtanP6) / (13 : Rat))) + (q11EdgeS003G000082P05AtanUp - q11EdgeS003G000082P05AtanDown)) = q11EdgeS003G000082P05AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_9faf015d71f952f3 : q11EdgeS003G000082P05AtanShifted.lo = N3.frac (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dea420c0a20455fc : q11EdgeS003G000082P05AtanShifted.hi = N3.frac (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanShifted_exact : atanS q11EdgeS003G000082P05AtanReduced = q11EdgeS003G000082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082P05AtanReduced q11EdgeS003G000082P05AtanRatio q11EdgeS003G000082P05AtanIndex q11EdgeS003G000082P05AtanSeries q11EdgeS003G000082P05AtanShifted
    q11EdgeS003G000082P05AtanIndex_exact q11EdgeS003G000082P05AtanRatio_exact q11EdgeS003G000082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G000082P05AtanSeries.lo = N3.frac (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9033980f4bdb530
  have hBridge9 : q11EdgeS003G000082P05AtanSeries.hi = N3.frac (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_cf0fde80a4c88dbf
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3655194445036856201746750698071868058667041853751357370308206328144948014903586701278882223204830449322122692107799469797037559923712534707143473 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G000082P05AtanSeries.lo) = N3.frac (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (-3655194445004379050817109445893086182368076799818262733515372224841084518966357550371380761441188081504766070598010423853170619169014085875956943 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G000082P05AtanSeries.hi) = N3.frac (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G000082P05AtanShifted.lo = N3.frac (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9faf015d71f952f3
  have hBridge21 : q11EdgeS003G000082P05AtanShifted.hi = N3.frac (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dea420c0a20455fc
  have hInt22 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G000082P05AtanSeries.lo) = q11EdgeS003G000082P05AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G000082P05AtanSeries.hi) = q11EdgeS003G000082P05AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G000082P05AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a73dddbb6a8ba56e : q11EdgeS003G000082P05AtanPositive.lo = N3.frac (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a37ef1322f7610e7 : q11EdgeS003G000082P05AtanPositive.hi = N3.frac (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G000082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082P05AtanPositive_exact : atanP q11EdgeS003G000082P05AtanMagnitude = q11EdgeS003G000082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082P05AtanMagnitude q11EdgeS003G000082P05AtanReduced q11EdgeS003G000082P05AtanShifted q11EdgeS003G000082P05AtanPositive
    q11EdgeS003G000082P05AtanReduced_exact q11EdgeS003G000082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P05AtanMagnitude = N3.frac (292806296937059846449) (40817664175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40817664175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40817664174999999999 rfl
  have hInt7 : (1 : Int) * 40817664175000000000 < (292806296937059846449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251988632762059846448 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082P05AtanShifted.lo = N3.frac (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9faf015d71f952f3
  have hBridge24 : q11EdgeS003G000082P05AtanShifted.hi = N3.frac (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_dea420c0a20455fc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (453484668978772401715663289581272850543860661308996601710438723371796945409649431210624207493180000775369570563124534234555036439410913010199089616321223922273 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P05AtanShifted.hi) = N3.frac (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) - (453484668975675139237950376727878720637877578467333399793747349016677475593323452541058670309304973120292145300022229954101958978865509847501970559865733705119 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) = (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P05AtanShifted.lo) = N3.frac (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082P05AtanPositive.lo = N3.frac (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a73dddbb6a8ba56e
  have hBridge46 : q11EdgeS003G000082P05AtanPositive.hi = N3.frac (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a37ef1322f7610e7
  have hInt47 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082P05AtanShifted.hi) = q11EdgeS003G000082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) = (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082P05AtanShifted.lo) = q11EdgeS003G000082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082P05AtanValue_exact : atanI q11EdgeS003G000082P05AtanArgument = q11EdgeS003G000082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082P05AtanArgument q11EdgeS003G000082P05AtanMagnitude q11EdgeS003G000082P05AtanPositive q11EdgeS003G000082P05AtanValue
    q11EdgeS003G000082P05AtanMagnitude_exact q11EdgeS003G000082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P05AtanArgument = N3.frac (292806296937059846449) (40817664175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40817664175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40817664174999999999 rfl
  have hInt7 : (0 : Int) * 40817664175000000000 ≤ (292806296937059846449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 292806296937059846449 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082P05AtanPositive.lo = N3.frac (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a73dddbb6a8ba56e
  have hBridge10 : q11EdgeS003G000082P05AtanPositive.hi = N3.frac (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601) (((4295825958251953125 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a37ef1322f7610e7
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1574816581739 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) ≤ (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2084416598581957543223533089112627601159976472181608793868206580751771851457819356661227682410381455440450584608858511862967591865648538313890885855520449626112 rfl
  have hInt13 : (4689373243544784312046947775588176793281774285323683744388222322006348884052264265536443395616799072150075899857522884786394498180964517762611291997783965494687 : Int) * 1099511627776 < ((1574816581739 : Int)+1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1189628435007603695255896003518888823836001037034415408669766021457417821848981588961599905529766525628004193966567486638639021170446179638109114144479550373887 rfl
  have hBridge14 : (rdn q11EdgeS003G000082P05AtanPositive.lo) = N3.frac (1574816581739) 1099511627776 := root129_rdn_cert (1574816581739 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1574816581741 : Int)-1) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) < (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2215847691511300959263851983902530476572008332580117979798208578018951556490860387610138592726285713515954924685331857176815077026499876843549399298154352869375 rfl
  have hInt17 : (4689373243547881574541030913609518729380154513628504528429893583907548474881280107217054881167208104533267463060325928972189849534387050917816444119419929301601 : Int) * 1099511627776 ≤ (1574816581741 : Int) * ((4295825958251953125 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1058197342078260279215577108728985948423969176635906222739764024190238116815940558012688995213862267552499853890094141324791536009594841108450600701845647130624 rfl
  have hBridge18 : (rup q11EdgeS003G000082P05AtanPositive.hi) = N3.frac (1574816581741) 1099511627776 := root129_rup_cert (1574816581741 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082P05AtanValue.lo = N3.frac (1574816581739) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082P05AtanValue.hi = N3.frac (1574816581741) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1574816581739 : Int) * 1099511627776 = (1574816581739 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082P05AtanPositive.lo) = q11EdgeS003G000082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1574816581741 : Int) * 1099511627776 = (1574816581741 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082P05AtanPositive.hi) = q11EdgeS003G000082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082P05 : EV := ⟨⟨((-628838970819 : Rat) / 1099511627776), ((-9825608919 : Rat) / 17179869184)⟩, ⟨((926852580399 : Rat) / 2199023255552), ((57928286275 : Rat) / 137438953472)⟩, ⟨((1574816581739 : Rat) / 1099511627776), ((1574816581741 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082P05AtU_exact : edge q11EdgeS003G000082P05U q11EdgeS003G000082Y = q11EdgeS003G000082P05 := by
  refine q11Edge082_exact q11EdgeS003G000082P05U q11EdgeS003G000082Y q11EdgeS003G000082P05LogArgument q11EdgeS003G000082P05AtanArgument q11EdgeS003G000082P05LogValue q11EdgeS003G000082P05AtanValue q11EdgeS003G000082P05
    q11EdgeS003G000082P05LogArgument_exact q11EdgeS003G000082P05AtanArgument_exact q11EdgeS003G000082P05LogValue_exact q11EdgeS003G000082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082P05U = N3.frac (3806481860181778003837) (2521476921398968002500) := rfl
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
  have hInt18 : (0 : Int) * 2521476921398968002500 ≤ (3806481860181778003837 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3806481860181778003837 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082P05LogValue.lo = N3.frac (926852580399) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082P05LogValue.hi = N3.frac (57928286275) (68719476736) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (926852580399 : Int) * (2199023255552 : Int) = (926852580399 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) = N3.frac (926852580399) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (57928286275 : Int) * (137438953472 : Int) = (57928286275 : Int) * 2 * 68719476736 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) = N3.frac (57928286275) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082P05AtanValue.lo = N3.frac (1574816581739) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082P05AtanValue.hi = N3.frac (1574816581741) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((926852580399 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1272170675153 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1272170675153) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3806481860181778003837 : Int) * (-1272170675153 : Int) * (5544786388493993031110628474880000 : Int) = (-4842494598025099870449280914562061 : Int) * 2521476921398968002500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) - (1 : Rat))) = N3.frac (-4842494598025099870449280914562061) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1574816581739 : Int) * (8663728732021864111110356992 : Int) = (2611388583807410042200703125 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.lo) = N3.frac (2611388583807410042200703125) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-4842494598025099870449280914562061 : Int) * 8663728732021864111110356992 + (2611388583807410042200703125 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (-3171205904388357443440830914562061 : Int) * 5544786388493993031110628474880000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.lo)) = N3.frac (-3171205904388357443440830914562061) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((57928286275 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-79510667197 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) - (1 : Rat)) = N3.frac (-79510667197) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2521476921398968002500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (346549149280874564444414279680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3806481860181778003837 : Int) * (-79510667197 : Int) * (346549149280874564444414279680000 : Int) = (-302655912376330836786818696034889 : Int) * 2521476921398968002500 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) - (1 : Rat))) = N3.frac (-302655912376330836786818696034889) (346549149280874564444414279680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1574816581741 : Int) * (8663728732021864111110356992 : Int) = (2611388583810726477414921875 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.hi) = N3.frac (2611388583810726477414921875) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (346549149280874564444414279680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (346549149280874564444414279680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-302655912376330836786818696034889 : Int) * 8663728732021864111110356992 + (2611388583810726477414921875 : Int) * 346549149280874564444414279680000) * (346549149280874564444414279680000 : Int) = (-198200369023901777690221821034889 : Int) * 346549149280874564444414279680000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.hi)) = N3.frac (-198200369023901777690221821034889) (346549149280874564444414279680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-628838970819 : Int) * 5544786388493993031110628474880000 ≤ (-3171205904388357443440830914562061 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4857366746812005463700322243313664 rfl
  have hInt80 : (-3171205904388357443440830914562061 : Int) * 1099511627776 < ((-628838970819 : Int)+1) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 687419641681987567410306231566335 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.lo))) = N3.frac (-628838970819) 1099511627776 := root129_rdn_cert (-628838970819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (346549149280874564444414279680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-628838970816 : Int)-1) * 346549149280874564444414279680000 < (-198200369023901777690221821034889 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17924927982741113763834821083135 rfl
  have hInt84 : (-198200369023901777690221821034889 : Int) * 1099511627776 ≤ (-628838970816 : Int) * 346549149280874564444414279680000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 328624221298133450680579458596864 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.hi))) = N3.frac (-628838970816) 1099511627776 := root129_rup_cert (-628838970816 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082P05.g.lo = N3.frac (-628838970819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-628838970819 : Int) * 1099511627776 = (-628838970819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.lo))) = q11EdgeS003G000082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082P05.g.hi = N3.frac (-9825608919) (17179869184) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-628838970816 : Int) * 17179869184 = (-9825608919 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082P05AtanValue.hi))) = q11EdgeS003G000082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082P05.l.lo = N3.frac (926852580399) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (926852580399 : Int) * 2199023255552 = (926852580399 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.lo) = q11EdgeS003G000082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082P05.l.hi = N3.frac (57928286275) (137438953472) := rfl
  have hInt102 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (57928286275 : Int) * 137438953472 = (57928286275 : Int) * 137438953472 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082P05LogValue.hi) = q11EdgeS003G000082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082P05.a.lo = N3.frac (1574816581739) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1574816581739 : Int) * 1099511627776 = (1574816581739 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082P05AtanValue.lo = q11EdgeS003G000082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082P05.a.hi = N3.frac (1574816581741) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1574816581741 : Int) * 1099511627776 = (1574816581741 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082P05AtanValue.hi = q11EdgeS003G000082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082P05_exact : edge (q11EdgeS003G000082X - pinnedEdge 5) q11EdgeS003G000082Y = q11EdgeS003G000082P05 := by
  rw [q11EdgeS003G000082P05U_exact]
  exact q11EdgeS003G000082P05AtU_exact

end Li2Lean.P0.Q11Data
end
