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
def q11EdgeS003G000082F03U : Rat := ((29675886782604526029549 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082F03LogArgument : Rat := ((881784527569045288562804172763038278421143401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082F03AtanArgument : Rat := ((29675886782604526029549 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082F03U_exact : q11EdgeS003G000082X + frequencyEdge 3 = q11EdgeS003G000082F03U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 2 + (7 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (29675886782604526029549 : Int) * 5042953842797936005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G000082X + frequencyEdge 3) = N3.frac (29675886782604526029549) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082F03U = N3.frac (29675886782604526029549) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29675886782604526029549 : Int) * 5042953842797936005000 = (29675886782604526029549 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X + frequencyEdge 3) = q11EdgeS003G000082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082F03LogArgument_exact : q11EdgeS003G000082F03U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082F03LogArgument := by
  have hBridge1 : q11EdgeS003G000082F03U = N3.frac (29675886782604526029549) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29675886782604526029549 : Int) * (29675886782604526029549 : Int) * (25431383460590469848806464288075360025000000 : Int) = (880658256333962007543701672763038278421143401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082F03U * q11EdgeS003G000082F03U) = N3.frac (880658256333962007543701672763038278421143401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03U ^ 2) = (q11EdgeS003G000082F03U * q11EdgeS003G000082F03U) := pow_two q11EdgeS003G000082F03U
  have hBridge8 : (q11EdgeS003G000082F03U ^ 2) = N3.frac (880658256333962007543701672763038278421143401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((880658256333962007543701672763038278421143401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (881784527569045288562804172763038278421143401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082F03U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (881784527569045288562804172763038278421143401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082F03LogArgument = N3.frac (881784527569045288562804172763038278421143401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (881784527569045288562804172763038278421143401 : Int) * 25431383460590469848806464288075360025000000 = (881784527569045288562804172763038278421143401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082F03U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082F03AtanArgument_exact : q11EdgeS003G000082F03U / q11EdgeS003G000082Y = q11EdgeS003G000082F03AtanArgument := by
  have hBridge1 : q11EdgeS003G000082F03U = N3.frac (29675886782604526029549) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29675886782604526029549 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (29675886782604526029549 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082F03U / q11EdgeS003G000082Y) = N3.frac (29675886782604526029549) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082F03AtanArgument = N3.frac (29675886782604526029549) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29675886782604526029549 : Int) * 1061259268550000000000 = (29675886782604526029549 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082F03U / q11EdgeS003G000082Y) = q11EdgeS003G000082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082F03LogK : Int := 5
def q11EdgeS003G000082F03LogDown : Rat := ((1191358138701 : Rat) / 1099511627776)
def q11EdgeS003G000082F03LogUp : Rat := ((595679069351 : Rat) / 549755813888)
def q11EdgeS003G000082F03LogY : Rat := ((91846510925 : Rat) / 2290869766477)
theorem q11EdgeS003G000082F03LogK_exact : logRed q11EdgeS003G000082F03LogArgument = q11EdgeS003G000082F03LogK := by
  have hBridge1 : q11EdgeS003G000082F03LogArgument = N3.frac (881784527569045288562804172763038278421143401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9265285435961222613566091978452928111583399 : Int) * 881784527569045288562804172763038278421143401 + (321256032083428405686739402080417249548268086 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082F03LogArgument.num = (881784527569045288562804172763038278421143401 : Int) ∧ q11EdgeS003G000082F03LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (-9265285435961222613566091978452928111583399) (321256032083428405686739402080417249548268086) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 881784527569045288562804172763038278421143401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (881784527569045288562804172763038278421143401 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 881784527569045288562804172763038278421143401 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25431383460590469848806464288075360025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25431383460590469848806464288075360025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25431383460590469848806464288075360025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (813804270738895035161806857218411520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (881784527569045288562804172763038278421143401 : Int) * 1 * (813804270738895035161806857218411520800000000 : Int) = (881784527569045288562804172763038278421143401 : Int) * 25431383460590469848806464288075360025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082F03LogArgument / pow2z (5 : Int)) = N3.frac (881784527569045288562804172763038278421143401) (813804270738895035161806857218411520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (813804270738895035161806857218411520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813804270738895035161806857218411520799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (881784527569045288562804172763038278421143401 : Int) * 3 ≤ (4 : Int) * 813804270738895035161806857218411520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 609863500248444274958814910584531247936569797 rfl
  have hBridge42 : (q11EdgeS003G000082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (813804270738895035161806857218411520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813804270738895035161806857218411520799999999 rfl
  have hInt45 : (2 : Int) * 813804270738895035161806857218411520800000000 ≤ (881784527569045288562804172763038278421143401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017745041229345795364798803852291793663430203 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G000082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G000082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 881784527569045288562804172763038278421143401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G000082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS003G000082F03LogDown_exact : rdn (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK) = q11EdgeS003G000082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogArgument = N3.frac (881784527569045288562804172763038278421143401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813804270738895035161806857218411520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881784527569045288562804172763038278421143401 : Int) * 1 * (813804270738895035161806857218411520800000000 : Int) = (881784527569045288562804172763038278421143401 : Int) * 25431383460590469848806464288075360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK) = N3.frac (881784527569045288562804172763038278421143401) (813804270738895035161806857218411520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813804270738895035161806857218411520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1191358138701 : Int) * 813804270738895035161806857218411520800000000 ≤ (881784527569045288562804172763038278421143401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 717466402172285822028125386085329607830706176 rfl
  have hInt18 : (881784527569045288562804172763038278421143401 : Int) * 1099511627776 < ((1191358138701 : Int)+1) * 813804270738895035161806857218411520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96337868566609213133681471133081912969293823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK)) = N3.frac (1191358138701) 1099511627776 := root129_rdn_cert (1191358138701 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F03LogDown = N3.frac (1191358138701) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191358138701 : Int) * 1099511627776 = (1191358138701 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK)) = q11EdgeS003G000082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F03LogUp_exact : rup (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK) = q11EdgeS003G000082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS003G000082F03LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogArgument = N3.frac (881784527569045288562804172763038278421143401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (813804270738895035161806857218411520800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (881784527569045288562804172763038278421143401 : Int) * 1 * (813804270738895035161806857218411520800000000 : Int) = (881784527569045288562804172763038278421143401 : Int) * 25431383460590469848806464288075360025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK) = N3.frac (881784527569045288562804172763038278421143401) (813804270738895035161806857218411520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (813804270738895035161806857218411520800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1191358138702 : Int)-1) * 813804270738895035161806857218411520800000000 < (881784527569045288562804172763038278421143401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 717466402172285822028125386085329607830706175 rfl
  have hInt18 : (881784527569045288562804172763038278421143401 : Int) * 1099511627776 ≤ (1191358138702 : Int) * 813804270738895035161806857218411520800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96337868566609213133681471133081912969293824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK)) = N3.frac (1191358138702) 1099511627776 := root129_rup_cert (1191358138702 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F03LogUp = N3.frac (595679069351) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1191358138702 : Int) * 549755813888 = (595679069351 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082F03LogArgument / pow2z q11EdgeS003G000082F03LogK)) = q11EdgeS003G000082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F03LogY_exact : logCoordinate q11EdgeS003G000082F03LogDown = q11EdgeS003G000082F03LogY := by
  have hBridge1 : q11EdgeS003G000082F03LogDown = N3.frac (1191358138701) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1191358138701 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (91846510925 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082F03LogDown - (1 : Rat)) = N3.frac (91846510925) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1191358138701 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2290869766477 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082F03LogDown + (1 : Rat)) = N3.frac (2290869766477) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (91846510925 : Int) * 1099511627776 * (2290869766477 : Int) = (91846510925 : Int) * 1099511627776 * (2290869766477 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082F03LogDown - (1 : Rat)) / (q11EdgeS003G000082F03LogDown + (1 : Rat))) = N3.frac (91846510925) (2290869766477) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082F03LogDown = ((q11EdgeS003G000082F03LogDown - (1 : Rat)) / (q11EdgeS003G000082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082F03LogDown = N3.frac (91846510925) (2290869766477) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt23 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91846510925 : Int) * 2290869766477 = (91846510925 : Int) * 2290869766477 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082F03LogDown = q11EdgeS003G000082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082F03LogH0 : Rat := ((2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132 : Rat) / 2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757)
def q11EdgeS003G000082F03LogH1 : Rat := ((175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911 : Rat) / 525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733)
def q11EdgeS003G000082F03LogH2 : Rat := ((100284683703121002914887866804304207091474816272163367892009066736427019641952 : Rat) / 500847653249749736352035431395161950935858842385365086217026571236083809600385)
def q11EdgeS003G000082F03LogH3 : Rat := ((2730109883188778929447820543012099750284682020433759 : Rat) / 19086875357332510175035697293870638565476512250183813)
def q11EdgeS003G000082F03LogH4 : Rat := ((57804849190664094942107444 : Rat) / 519560344408880066786161371)
def q11EdgeS003G000082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F03LogP1 : Rat := ((8435781569096144355625 : Rat) / 5248084286958384512991529)
def q11EdgeS003G000082F03LogP2 : Rat := ((71162410681502207327298756688368546469140625 : Rat) / 27542388683019495202071713266768598218580825757841)
def q11EdgeS003G000082F03LogP3 : Rat := ((600310552439466913924138249058853153417363364476934019338134765625 : Rat) / 144544777272655046566243991744635483675572537484953848836082704541438328889)
def q11EdgeS003G000082F03LogP4 : Rat := ((5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625 : Rat) / 758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281)
def q11EdgeS003G000082F03LogP5 : Rat := ((42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625 : Rat) / 3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649)
def q11EdgeS003G000082F03LogP6 : Rat := ((360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625 : Rat) / 20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321)
theorem q11EdgeS003G000082F03LogH6_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 6 0 = q11EdgeS003G000082F03LogH6 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082F03LogH5_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 5 1 = q11EdgeS003G000082F03LogH5 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8435781569096144355625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5248084286958384512991529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH6)) = q11EdgeS003G000082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 5 0 q11EdgeS003G000082F03LogH6 q11EdgeS003G000082F03LogH5 q11EdgeS003G000082F03LogH6_exact hBridge32
theorem q11EdgeS003G000082F03LogH4_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 4 2 = q11EdgeS003G000082F03LogH4 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH4 = N3.frac (57804849190664094942107444) (519560344408880066786161371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57728927156542229642906819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8435781569096144355625 : Int) * (1 : Int) * (57728927156542229642906819 : Int) = (8435781569096144355625 : Int) * 5248084286958384512991529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH5) = N3.frac (8435781569096144355625) (57728927156542229642906819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57728927156542229642906819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (519560344408880066786161371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57728927156542229642906819 + (8435781569096144355625 : Int) * 9) * (519560344408880066786161371 : Int) = (57804849190664094942107444 : Int) * 9 * 57728927156542229642906819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH5)) = N3.frac (57804849190664094942107444) (519560344408880066786161371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (519560344408880066786161371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (519560344408880066786161371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (57804849190664094942107444 : Int) * 519560344408880066786161371 = (57804849190664094942107444 : Int) * 519560344408880066786161371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH5)) = q11EdgeS003G000082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 4 1 q11EdgeS003G000082F03LogH5 q11EdgeS003G000082F03LogH4 q11EdgeS003G000082F03LogH5_exact hBridge32
theorem q11EdgeS003G000082F03LogH3_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 3 3 = q11EdgeS003G000082F03LogH3 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH3 = N3.frac (2730109883188778929447820543012099750284682020433759) (19086875357332510175035697293870638565476512250183813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F03LogH4 = N3.frac (57804849190664094942107444) (519560344408880066786161371) := rfl
  have hInt19 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (519560344408880066786161371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2726696479618930025005099613410091223639501750026259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8435781569096144355625 : Int) * (57804849190664094942107444 : Int) * (2726696479618930025005099613410091223639501750026259 : Int) = (487629081406986348960132800286932377882895772500 : Int) * 5248084286958384512991529 * 519560344408880066786161371 := rfl
  have hBridge23 : ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH4) = N3.frac (487629081406986348960132800286932377882895772500) (2726696479618930025005099613410091223639501750026259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2726696479618930025005099613410091223639501750026259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (19086875357332510175035697293870638565476512250183813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2726696479618930025005099613410091223639501750026259 + (487629081406986348960132800286932377882895772500 : Int) * 7) * (19086875357332510175035697293870638565476512250183813 : Int) = (2730109883188778929447820543012099750284682020433759 : Int) * 7 * 2726696479618930025005099613410091223639501750026259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH4)) = N3.frac (2730109883188778929447820543012099750284682020433759) (19086875357332510175035697293870638565476512250183813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19086875357332510175035697293870638565476512250183813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19086875357332510175035697293870638565476512250183813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2730109883188778929447820543012099750284682020433759 : Int) * 19086875357332510175035697293870638565476512250183813 = (2730109883188778929447820543012099750284682020433759 : Int) * 19086875357332510175035697293870638565476512250183813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH4)) = q11EdgeS003G000082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 3 2 q11EdgeS003G000082F03LogH4 q11EdgeS003G000082F03LogH3 q11EdgeS003G000082F03LogH4_exact hBridge32
theorem q11EdgeS003G000082F03LogH2_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 2 4 = q11EdgeS003G000082F03LogH2 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH2 = N3.frac (100284683703121002914887866804304207091474816272163367892009066736427019641952) (500847653249749736352035431395161950935858842385365086217026571236083809600385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F03LogH3 = N3.frac (2730109883188778929447820543012099750284682020433759) (19086875357332510175035697293870638565476512250183813) := rfl
  have hInt19 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (19086875357332510175035697293870638565476512250183813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100169530649949947270407086279032390187171768477073017243405314247216761920077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8435781569096144355625 : Int) * (2730109883188778929447820543012099750284682020433759 : Int) * (100169530649949947270407086279032390187171768477073017243405314247216761920077 : Int) = (23030610634211128896156105054363380860609559018070129720750497842051544375 : Int) * 5248084286958384512991529 * 19086875357332510175035697293870638565476512250183813 := rfl
  have hBridge23 : ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH3) = N3.frac (23030610634211128896156105054363380860609559018070129720750497842051544375) (100169530649949947270407086279032390187171768477073017243405314247216761920077) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100169530649949947270407086279032390187171768477073017243405314247216761920077 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (500847653249749736352035431395161950935858842385365086217026571236083809600385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100169530649949947270407086279032390187171768477073017243405314247216761920077 + (23030610634211128896156105054363380860609559018070129720750497842051544375 : Int) * 5) * (500847653249749736352035431395161950935858842385365086217026571236083809600385 : Int) = (100284683703121002914887866804304207091474816272163367892009066736427019641952 : Int) * 5 * 100169530649949947270407086279032390187171768477073017243405314247216761920077 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH3)) = N3.frac (100284683703121002914887866804304207091474816272163367892009066736427019641952) (500847653249749736352035431395161950935858842385365086217026571236083809600385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (500847653249749736352035431395161950935858842385365086217026571236083809600385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (500847653249749736352035431395161950935858842385365086217026571236083809600385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (100284683703121002914887866804304207091474816272163367892009066736427019641952 : Int) * 500847653249749736352035431395161950935858842385365086217026571236083809600385 = (100284683703121002914887866804304207091474816272163367892009066736427019641952 : Int) * 500847653249749736352035431395161950935858842385365086217026571236083809600385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH3)) = q11EdgeS003G000082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 2 3 q11EdgeS003G000082F03LogH3 q11EdgeS003G000082F03LogH2 q11EdgeS003G000082F03LogH3_exact hBridge32
theorem q11EdgeS003G000082F03LogH1_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 1 5 = q11EdgeS003G000082F03LogH1 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH1 = N3.frac (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911) (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F03LogH2 = N3.frac (100284683703121002914887866804304207091474816272163367892009066736427019641952) (500847653249749736352035431395161950935858842385365086217026571236083809600385) := rfl
  have hInt19 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (500847653249749736352035431395161950935858842385365086217026571236083809600385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8435781569096144355625 : Int) * (100284683703121002914887866804304207091474816272163367892009066736427019641952 : Int) * (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) = (169195937289084926091979970023226400144890601620732685652355775837349811903442211660200538651436000 : Int) * 5248084286958384512991529 * 500847653249749736352035431395161950935858842385365086217026571236083809600385 := rfl
  have hBridge23 : ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH2) = N3.frac (169195937289084926091979970023226400144890601620732685652355775837349811903442211660200538651436000) (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 + (169195937289084926091979970023226400144890601620732685652355775837349811903442211660200538651436000 : Int) * 3) * (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) = (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911 : Int) * 3 * 525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH2)) = N3.frac (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911) (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911 : Int) * 525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 = (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911 : Int) * 525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH2)) = q11EdgeS003G000082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 1 4 q11EdgeS003G000082F03LogH2 q11EdgeS003G000082F03LogH1 q11EdgeS003G000082F03LogH2_exact hBridge32
theorem q11EdgeS003G000082F03LogH0_exact : hsum (q11EdgeS003G000082F03LogY ^ 2) 0 6 = q11EdgeS003G000082F03LogH0 := by
  have hBridge1 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt2 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge6 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge8 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F03LogH0 = N3.frac (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132) (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F03LogH1 = N3.frac (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911) (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733) := rfl
  have hInt19 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8435781569096144355625 : Int) * (175401909215955288861056759943031608706234416561702720642884125800904858643877176602074789664410111911 : Int) * (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) = (1479652192948230770039136387606640577049745312352748209956920475562970050087238855755787840306633325006383288564417232349375 : Int) * 5248084286958384512991529 * 525698139835998611804894339919025146918268577880245963871695310075202526495921203171243767377276027733 := rfl
  have hBridge23 : ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH1) = N3.frac (1479652192948230770039136387606640577049745312352748209956920475562970050087238855755787840306633325006383288564417232349375) (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 + (1479652192948230770039136387606640577049745312352748209956920475562970050087238855755787840306633325006383288564417232349375 : Int) * 1) * (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) = (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132 : Int) * 1 * 2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH1)) = N3.frac (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132) (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132 : Int) * 2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 = (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132 : Int) * 2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F03LogY ^ 2) * q11EdgeS003G000082F03LogH1)) = q11EdgeS003G000082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 0 5 q11EdgeS003G000082F03LogH1 q11EdgeS003G000082F03LogH0 q11EdgeS003G000082F03LogH1_exact hBridge32
theorem q11EdgeS003G000082F03LogP0_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F03LogP0 := by
  have hBridge1 : q11EdgeS003G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082F03LogP1_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F03LogP1 := by
  have hBridge1 : q11EdgeS003G000082F03LogP1 = N3.frac (8435781569096144355625) (5248084286958384512991529) := rfl
  have hBridge2 : q11EdgeS003G000082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt4 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge8 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge10 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8435781569096144355625 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 1 * 5248084286958384512991529 := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogP0 * (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8435781569096144355625 : Int) * 5248084286958384512991529 = (8435781569096144355625 : Int) * 5248084286958384512991529 := rfl
  have hBridge19 : (q11EdgeS003G000082F03LogP0 * (q11EdgeS003G000082F03LogY ^ 2)) = q11EdgeS003G000082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 0 q11EdgeS003G000082F03LogP0 q11EdgeS003G000082F03LogP1 q11EdgeS003G000082F03LogP0_exact hBridge19
theorem q11EdgeS003G000082F03LogP2_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F03LogP2 := by
  have hBridge1 : q11EdgeS003G000082F03LogP2 = N3.frac (71162410681502207327298756688368546469140625) (27542388683019495202071713266768598218580825757841) := rfl
  have hBridge2 : q11EdgeS003G000082F03LogP1 = N3.frac (8435781569096144355625) (5248084286958384512991529) := rfl
  have hBridge3 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt4 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge8 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge10 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge9.trans hBridge8
  have hInt11 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27542388683019495202071713266768598218580825757841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8435781569096144355625 : Int) * (8435781569096144355625 : Int) * (27542388683019495202071713266768598218580825757841 : Int) = (71162410681502207327298756688368546469140625 : Int) * 5248084286958384512991529 * 5248084286958384512991529 := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogP1 * (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (71162410681502207327298756688368546469140625) (27542388683019495202071713266768598218580825757841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27542388683019495202071713266768598218580825757841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27542388683019495202071713266768598218580825757841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (71162410681502207327298756688368546469140625 : Int) * 27542388683019495202071713266768598218580825757841 = (71162410681502207327298756688368546469140625 : Int) * 27542388683019495202071713266768598218580825757841 := rfl
  have hBridge19 : (q11EdgeS003G000082F03LogP1 * (q11EdgeS003G000082F03LogY ^ 2)) = q11EdgeS003G000082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 1 q11EdgeS003G000082F03LogP1 q11EdgeS003G000082F03LogP2 q11EdgeS003G000082F03LogP1_exact hBridge19
theorem q11EdgeS003G000082F03LogP3_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F03LogP3 := by
  have hBridge1 : q11EdgeS003G000082F03LogP3 = N3.frac (600310552439466913924138249058853153417363364476934019338134765625) (144544777272655046566243991744635483675572537484953848836082704541438328889) := rfl
  have hBridge2 : q11EdgeS003G000082F03LogP2 = N3.frac (71162410681502207327298756688368546469140625) (27542388683019495202071713266768598218580825757841) := rfl
  have hBridge3 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt4 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge8 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge10 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge9.trans hBridge8
  have hInt11 : (27542388683019495202071713266768598218580825757841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144544777272655046566243991744635483675572537484953848836082704541438328889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (71162410681502207327298756688368546469140625 : Int) * (8435781569096144355625 : Int) * (144544777272655046566243991744635483675572537484953848836082704541438328889 : Int) = (600310552439466913924138249058853153417363364476934019338134765625 : Int) * 27542388683019495202071713266768598218580825757841 * 5248084286958384512991529 := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogP2 * (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (600310552439466913924138249058853153417363364476934019338134765625) (144544777272655046566243991744635483675572537484953848836082704541438328889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144544777272655046566243991744635483675572537484953848836082704541438328889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144544777272655046566243991744635483675572537484953848836082704541438328889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (600310552439466913924138249058853153417363364476934019338134765625 : Int) * 144544777272655046566243991744635483675572537484953848836082704541438328889 = (600310552439466913924138249058853153417363364476934019338134765625 : Int) * 144544777272655046566243991744635483675572537484953848836082704541438328889 := rfl
  have hBridge19 : (q11EdgeS003G000082F03LogP2 * (q11EdgeS003G000082F03LogY ^ 2)) = q11EdgeS003G000082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 2 q11EdgeS003G000082F03LogP2 q11EdgeS003G000082F03LogP3 q11EdgeS003G000082F03LogP2_exact hBridge19
theorem q11EdgeS003G000082F03LogP4_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F03LogP4 := by
  have hBridge1 : q11EdgeS003G000082F03LogP4 = N3.frac (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625) (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281) := rfl
  have hBridge2 : q11EdgeS003G000082F03LogP3 = N3.frac (600310552439466913924138249058853153417363364476934019338134765625) (144544777272655046566243991744635483675572537484953848836082704541438328889) := rfl
  have hBridge3 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt4 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge8 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge10 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge9.trans hBridge8
  have hInt11 : (144544777272655046566243991744635483675572537484953848836082704541438328889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (600310552439466913924138249058853153417363364476934019338134765625 : Int) * (8435781569096144355625 : Int) * (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 : Int) = (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625 : Int) * 144544777272655046566243991744635483675572537484953848836082704541438328889 * 5248084286958384512991529 := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogP3 * (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625) (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625 : Int) * 758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 = (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625 : Int) * 758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 := rfl
  have hBridge19 : (q11EdgeS003G000082F03LogP3 * (q11EdgeS003G000082F03LogY ^ 2)) = q11EdgeS003G000082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 3 q11EdgeS003G000082F03LogP3 q11EdgeS003G000082F03LogP4 q11EdgeS003G000082F03LogP3_exact hBridge19
theorem q11EdgeS003G000082F03LogP5_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F03LogP5 := by
  have hBridge1 : q11EdgeS003G000082F03LogP5 = N3.frac (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625) (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649) := rfl
  have hBridge2 : q11EdgeS003G000082F03LogP4 = N3.frac (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625) (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281) := rfl
  have hBridge3 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt4 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge8 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge10 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge9.trans hBridge8
  have hInt11 : (758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5064088694002779451905735223876348639964902433767160993325843671162416021655426025390625 : Int) * (8435781569096144355625 : Int) * (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 : Int) = (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625 : Int) * 758583174366520363354825887329040616043677601558796484663340995779513025246639542815647571972981281 * 5248084286958384512991529 := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogP4 * (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625) (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625 : Int) * 3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 = (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625 : Int) * 3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 := rfl
  have hBridge19 : (q11EdgeS003G000082F03LogP4 * (q11EdgeS003G000082F03LogY ^ 2)) = q11EdgeS003G000082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 4 q11EdgeS003G000082F03LogP4 q11EdgeS003G000082F03LogP5 q11EdgeS003G000082F03LogP4_exact hBridge19
theorem q11EdgeS003G000082F03LogP6_exact : (q11EdgeS003G000082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F03LogP6 := by
  have hBridge1 : q11EdgeS003G000082F03LogP6 = N3.frac (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625) (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321) := rfl
  have hBridge2 : q11EdgeS003G000082F03LogP5 = N3.frac (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625) (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649) := rfl
  have hBridge3 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hInt4 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge8 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge10 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge9.trans hBridge8
  have hInt11 : (3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42719546069136811279471068159332658183375597412323530612064421987556154046414542616953397381386661529541015625 : Int) * (8435781569096144355625 : Int) * (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 : Int) = (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625 : Int) * 3981108437743947889550297725425883628744240641863564578074149097067438092700710743459933305676509840866017129567118028568649 * 5248084286958384512991529 := rfl
  have hBridge15 : (q11EdgeS003G000082F03LogP5 * (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625) (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625 : Int) * 20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 = (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625 : Int) * 20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 := rfl
  have hBridge19 : (q11EdgeS003G000082F03LogP5 * (q11EdgeS003G000082F03LogY ^ 2)) = q11EdgeS003G000082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03LogY ^ 2) 5 q11EdgeS003G000082F03LogP5 q11EdgeS003G000082F03LogP6 q11EdgeS003G000082F03LogP5_exact hBridge19
def q11EdgeS003G000082F03LogPositive : QI := ⟨((3898828370069 : Rat) / 1099511627776), ((3898828370071 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082F03LogPositive_exact : logPos q11EdgeS003G000082F03LogArgument q11EdgeS003G000082F03LogK = q11EdgeS003G000082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082F03LogArgument q11EdgeS003G000082F03LogK q11EdgeS003G000082F03LogDown q11EdgeS003G000082F03LogUp q11EdgeS003G000082F03LogY q11EdgeS003G000082F03LogH0 q11EdgeS003G000082F03LogP6 q11EdgeS003G000082F03LogPositive
    q11EdgeS003G000082F03LogDown_exact q11EdgeS003G000082F03LogUp_exact q11EdgeS003G000082F03LogY_exact q11EdgeS003G000082F03LogH0_exact q11EdgeS003G000082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03LogDown = N3.frac (1191358138701) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F03LogUp = N3.frac (595679069351) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082F03LogY = N3.frac (91846510925) (2290869766477) := rfl
  have hBridge7 : q11EdgeS003G000082F03LogH0 = N3.frac (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132) (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757) := rfl
  have hBridge8 : q11EdgeS003G000082F03LogP6 = N3.frac (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625) (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1191358138701 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1191358138700 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2290869766477 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2290869766476 rfl
  have hInt15 : (0 : Int) * 2290869766477 ≤ (91846510925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91846510925 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G000082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (91846510925 : Int) * (2760387799549504118228395460107743995296808510123803000815342244743297568291679784073489568674127953045156254078577211030423132 : Int) * (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) = (253531988188560240073196815272006310541131471442718845416934115389429303926627700874507400672101830804209830908560117621361788700610717100 : Int) * 2290869766477 * 2758908147356555887458356323720137354719758764811450252605385324267734598241592545217733780833821319720149870790012793798073757 := rfl
  have hBridge21 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0) = N3.frac (253531988188560240073196815272006310541131471442718845416934115389429303926627700874507400672101830804209830908560117621361788700610717100) (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (253531988188560240073196815272006310541131471442718845416934115389429303926627700874507400672101830804209830908560117621361788700610717100 : Int) * (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) = (507063976377120480146393630544012621082262942885437690833868230778858607853255401749014801344203661608419661817120235242723577401221434200 : Int) * 1 * 6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) = N3.frac (507063976377120480146393630544012621082262942885437690833868230778858607853255401749014801344203661608419661817120235242723577401221434200) (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (47863583336828324821799566266512511682391179960038669134998153081707829204635608730229206797129538777055704554244344916967729068602850684917694307494535830637117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (91846510925 : Int) * (360372759370177955560203005267673170882106380106301962902817603327986447360250237340956259103370548585231431580643713474273681640625 : Int) * (47863583336828324821799566266512511682391179960038669134998153081707829204635608730229206797129538777055704554244344916967729068602850684917694307494535830637117 : Int) = (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * 2290869766477 * 20893192636801454882025481446677033421692219852663366227025289307265128141321911621412814504670374290638718053433717718146290170668335702112931974321 := rfl
  have hBridge31 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) = N3.frac (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125) (47863583336828324821799566266512511682391179960038669134998153081707829204635608730229206797129538777055704554244344916967729068602850684917694307494535830637117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2290869766477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (91846510925 : Int) * (91846510925 : Int) * (5248084286958384512991529 : Int) = (8435781569096144355625 : Int) * 2290869766477 * 2290869766477 := rfl
  have hBridge36 : (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) = N3.frac (8435781569096144355625) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G000082F03LogY ^ 2) = (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogY) := pow_two q11EdgeS003G000082F03LogY
  have hBridge38 : (q11EdgeS003G000082F03LogY ^ 2) = N3.frac (8435781569096144355625) (5248084286958384512991529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5248084286958384512991529 - (8435781569096144355625 : Int) * 1) * (5248084286958384512991529 : Int) = (5239648505389288368635904 : Int) * 1 * 5248084286958384512991529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2)) = N3.frac (5239648505389288368635904) (5248084286958384512991529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (47863583336828324821799566266512511682391179960038669134998153081707829204635608730229206797129538777055704554244344916967729068602850684917694307494535830637117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5248084286958384512991529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (47786647313688017463222612884922631438572703326086621354836772940692828200685977252643078768994889645524172919398191838318562579031021958081212140739973707988992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5239648505389288368635904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * 5248084286958384512991529 * (47786647313688017463222612884922631438572703326086621354836772940692828200685977252643078768994889645524172919398191838318562579031021958081212140739973707988992 : Int) = (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * 47863583336828324821799566266512511682391179960038669134998153081707829204635608730229206797129538777055704554244344916967729068602850684917694307494535830637117 * (5239648505389288368635904 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))) = N3.frac (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125) (47786647313688017463222612884922631438572703326086621354836772940692828200685977252643078768994889645524172919398191838318562579031021958081212140739973707988992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (47786647313688017463222612884922631438572703326086621354836772940692828200685977252643078768994889645524172919398191838318562579031021958081212140739973707988992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * (23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 : Int) = (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * 1 * 47786647313688017463222612884922631438572703326086621354836772940692828200685977252643078768994889645524172919398191838318562579031021958081212140739973707988992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2)))) = N3.frac (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125) (23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS003G000082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS003G000082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G000082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G000082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((595679069351 : Int) * 1099511627776 - (1191358138701 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G000082F03LogUp - q11EdgeS003G000082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1191358138701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1191358138701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1191358138701 : Int) = (1 : Int) * 1099511627776 * (1191358138701 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G000082F03LogUp - q11EdgeS003G000082F03LogDown) / q11EdgeS003G000082F03LogDown) = N3.frac (1) (1191358138701) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((507063976377120480146393630544012621082262942885437690833868230778858607853255401749014801344203661608419661817120235242723577401221434200 : Int) * 23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 - (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * 6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089) * (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) = (442806167660188117047771712974572117618261263814467629252737930298462508149913674115779828068888438287736946673103782437355852584950902790175971941272037240455925 : Int) * 6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 * 23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) = N3.frac (442806167660188117047771712974572117618261263814467629252737930298462508149913674115779828068888438287736946673103782437355852584950902790175971941272037240455925) (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G000082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((442806167660188117047771712974572117618261263814467629252737930298462508149913674115779828068888438287736946673103782437355852584950902790175971941272037240455925 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576) * (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 : Int) = (1866478207901453336775718571427370704066927863677823421636029084959589102038044061389834064636778963847597509026397613762931388806419351623150246193193369867395961279575852130021 : Int) * 5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogK : Rat) * L2.lo)) = N3.frac (1866478207901453336775718571427370704066927863677823421636029084959589102038044061389834064636778963847597509026397613762931388806419351623150246193193369867395961279575852130021) (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((507063976377120480146393630544012621082262942885437690833868230778858607853255401749014801344203661608419661817120235242723577401221434200 : Int) * 23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 + (33098980580565445714554349818535176438752775527445665897102581717346223595725160834669982001684853794956701974324982848147447407245635986328125 : Int) * 6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089) * (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) = (442806167660188132339500741195808037742370879977719143956520223978360152611306427529735129293912743905268631451506235707352164723092978634296674088755862924049675 : Int) * 6320299263266205890756724244383007277709218275321381005121801738637828080099530528891533849617930545050843689488158332432035581591012044089 * 23893323656844008731611306442461315719286351663043310677418386470346414100342988626321539384497444822762086459699095919159281289515510979040606070369986853994496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) = N3.frac (442806167660188132339500741195808037742370879977719143956520223978360152611306427529735129293912743905268631451506235707352164723092978634296674088755862924049675) (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1191358138701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((442806167660188132339500741195808037742370879977719143956520223978360152611306427529735129293912743905268631451506235707352164723092978634296674088755862924049675 : Int) * 1191358138701 + (1 : Int) * 5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576) * (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) = (442806167664820960693490927596713028346610295948857888667386289950678658759836844373254779776522701625227841057683145071159673035338822084432863763747541236727051 : Int) * 5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 * 1191358138701 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogUp - q11EdgeS003G000082F03LogDown) / q11EdgeS003G000082F03LogDown)) = N3.frac (442806167664820960693490927596713028346610295948857888667386289950678658759836844373254779776522701625227841057683145071159673035338822084432863763747541236727051) (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G000082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((442806167664820960693490927596713028346610295948857888667386289950678658759836844373254779776522701625227841057683145071159673035338822084432863763747541236727051 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576) * (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 : Int) = (1866478207901895159178035237405401456326502762500172309944594615338219852164152365092257642898491077724025376188498778714646288852895751529393175815067789954930200668163549618459 : Int) * 5519357764730966017002211788208563931155147234163004766483647274650021657179230372680275597818909754058041972190491157325793977878083036158380002255466963272728576 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogUp - q11EdgeS003G000082F03LogDown) / q11EdgeS003G000082F03LogDown)) + ((q11EdgeS003G000082F03LogK : Rat) * L2.hi)) = N3.frac (1866478207901895159178035237405401456326502762500172309944594615338219852164152365092257642898491077724025376188498778714646288852895751529393175815067789954930200668163549618459) (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3898828370069 : Int) * 526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 ≤ (1866478207901453336775718571427370704066927863677823421636029084959589102038044061389834064636778963847597509026397613762931388806419351623150246193193369867395961279575852130021 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 251560230369564723316907580223772727778522191212204422516515342636154783714735154768111417083220862380503968871854742990899290429598261352074270470043698140312998341666507063296 rfl
  have hInt114 : (1866478207901453336775718571427370704066927863677823421636029084959589102038044061389834064636778963847597509026397613762931388806419351623150246193193369867395961279575852130021 : Int) * 1099511627776 < ((3898828370069 : Int)+1) * 526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274806743958568479903670783977636033356116331332942974189459929985955741147480876562023508551059318937592380099558979746011908937742116089177484505796580797287001658333492936703 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogK : Rat) * L2.lo))) = N3.frac (3898828370069) 1099511627776 := root129_rdn_cert (3898828370069 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3898828370071 : Int)-1) * 526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 < (1866478207901895159178035237405401456326502762500172309944594615338219852164152365092257642898491077724025376188498778714646288852895751529393175815067789954930200668163549618459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 210982124800531683014200687933351052595215300601958695983613747219302538774435174215591356418022220712157152346371213028392605143755216948974322195007375482827261581998826717183 rfl
  have hInt118 : (1866478207901895159178035237405401456326502762500172309944594615338219852164152365092257642898491077724025376188498778714646288852895751529393175815067789954930200668163549618459 : Int) * 1099511627776 ≤ (3898828370071 : Int) * 526366974328133203220578364201408761134638522545147396705975272622110524862216031330134925634280181318096348971413722736911199367340377441251754975840278937600000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 315384849527601520206377676268057708539423221943188700722361525402807986087780857114543569216257960605939196625042509708518594223585160492277432780832903454772738418001173282816 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogUp - q11EdgeS003G000082F03LogDown) / q11EdgeS003G000082F03LogDown)) + ((q11EdgeS003G000082F03LogK : Rat) * L2.hi))) = N3.frac (3898828370071) 1099511627776 := root129_rup_cert (3898828370071 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G000082F03LogPositive.lo = N3.frac (3898828370069) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G000082F03LogPositive.hi = N3.frac (3898828370071) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3898828370069 : Int) * 1099511627776 = (3898828370069 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) - ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogK : Rat) * L2.lo))) = q11EdgeS003G000082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3898828370071 : Int) * 1099511627776 = (3898828370071 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogH0)) + ((2 : Rat) * ((q11EdgeS003G000082F03LogY * q11EdgeS003G000082F03LogP6) / ((1 : Rat) - (q11EdgeS003G000082F03LogY ^ 2))))) + ((q11EdgeS003G000082F03LogUp - q11EdgeS003G000082F03LogDown) / q11EdgeS003G000082F03LogDown)) + ((q11EdgeS003G000082F03LogK : Rat) * L2.hi))) = q11EdgeS003G000082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G000082F03LogValue : QI := ⟨((3898828370069 : Rat) / 1099511627776), ((3898828370071 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G000082F03LogValue_exact : logI q11EdgeS003G000082F03LogArgument = q11EdgeS003G000082F03LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082F03LogArgument q11EdgeS003G000082F03LogK q11EdgeS003G000082F03LogPositive q11EdgeS003G000082F03LogValue q11EdgeS003G000082F03LogK_exact q11EdgeS003G000082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03LogArgument = N3.frac (881784527569045288562804172763038278421143401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (881784527569045288562804172763038278421143401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 881784527569045288562804172763038278421143400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F03LogPositive.lo = N3.frac (3898828370069) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G000082F03LogPositive.hi = N3.frac (3898828370071) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G000082F03LogValue.lo = N3.frac (3898828370069) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G000082F03LogValue.hi = N3.frac (3898828370071) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3898828370069 : Int) * 1099511627776 = (3898828370069 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G000082F03LogPositive.lo = q11EdgeS003G000082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3898828370071 : Int) * 1099511627776 = (3898828370071 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G000082F03LogPositive.hi = q11EdgeS003G000082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082F03AtanMagnitude : Rat := ((29675886782604526029549 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082F03AtanReduced : Rat := ((1061259268550000000000 : Rat) / 29675886782604526029549)
def q11EdgeS003G000082F03AtanRatio : Rat := ((1061259268550000000000 : Rat) / 29675886782604526029549)
def q11EdgeS003G000082F03AtanDown : Rat := ((39320371937 : Rat) / 1099511627776)
def q11EdgeS003G000082F03AtanUp : Rat := ((19660185969 : Rat) / 549755813888)
def q11EdgeS003G000082F03AtanIndex : Nat := 0
theorem q11EdgeS003G000082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082F03AtanArgument = q11EdgeS003G000082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082F03AtanArgument = N3.frac (29675886782604526029549) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (29675886782604526029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29675886782604526029549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082F03AtanMagnitude = N3.frac (29675886782604526029549) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29675886782604526029549 : Int) * 1061259268550000000000 = (29675886782604526029549 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082F03AtanArgument = q11EdgeS003G000082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082F03AtanMagnitude = q11EdgeS003G000082F03AtanReduced := by
  have hBridge1 : q11EdgeS003G000082F03AtanMagnitude = N3.frac (29675886782604526029549) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (29675886782604526029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28614627514054526029548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (29675886782604526029549 : Int) = (1061259268550000000000 : Int) * 1 * (29675886782604526029549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082F03AtanMagnitude) = N3.frac (1061259268550000000000) (29675886782604526029549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082F03AtanReduced = N3.frac (1061259268550000000000) (29675886782604526029549) := rfl
  have hInt14 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 29675886782604526029549 = (1061259268550000000000 : Int) * 29675886782604526029549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082F03AtanMagnitude) = q11EdgeS003G000082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082F03AtanIndex_exact : atIdx q11EdgeS003G000082F03AtanReduced = q11EdgeS003G000082F03AtanIndex := by
  have hBridge1 : q11EdgeS003G000082F03AtanReduced = N3.frac (1061259268550000000000) (29675886782604526029549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29675886782604526029549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29675886782604526029548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 29675886782604526029549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21185812634204526029548 rfl
  have hBridge13 : q11EdgeS003G000082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082F03AtanIndex]
theorem q11EdgeS003G000082F03AtanRatio_exact : (q11EdgeS003G000082F03AtanReduced - (q11EdgeS003G000082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082F03AtanReduced * ((q11EdgeS003G000082F03AtanIndex : Rat) / 4)) = q11EdgeS003G000082F03AtanRatio := by
  have hBridge1 : q11EdgeS003G000082F03AtanReduced = N3.frac (1061259268550000000000) (29675886782604526029549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 29675886782604526029549) * (29675886782604526029549 : Int) = (1061259268550000000000 : Int) * 29675886782604526029549 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082F03AtanReduced - ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (29675886782604526029549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29675886782604526029549 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082F03AtanReduced * ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082F03AtanReduced * ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (29675886782604526029549 : Int) = (1061259268550000000000 : Int) * 29675886782604526029549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F03AtanReduced - ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F03AtanReduced * ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (29675886782604526029549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082F03AtanRatio = N3.frac (1061259268550000000000) (29675886782604526029549) := rfl
  have hInt35 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29675886782604526029549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 29675886782604526029549 = (1061259268550000000000 : Int) * 29675886782604526029549 := rfl
  have hBridge38 : ((q11EdgeS003G000082F03AtanReduced - ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F03AtanReduced * ((q11EdgeS003G000082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082F03AtanDown_exact : rdn q11EdgeS003G000082F03AtanRatio = q11EdgeS003G000082F03AtanDown := by
  have hBridge1 : q11EdgeS003G000082F03AtanRatio = N3.frac (1061259268550000000000) (29675886782604526029549) := rfl
  have hInt2 : 0 < (29675886782604526029549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (39320371937 : Int) * 29675886782604526029549 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3465398183335467633587 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((39320371937 : Int)+1) * 29675886782604526029549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26210488599269058395961 rfl
  have hBridge5 : (rdn q11EdgeS003G000082F03AtanRatio) = N3.frac (39320371937) 1099511627776 := root129_rdn_cert (39320371937 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39320371937 : Int) * 1099511627776 = (39320371937 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082F03AtanRatio) = q11EdgeS003G000082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082F03AtanUp_exact : rup q11EdgeS003G000082F03AtanRatio = q11EdgeS003G000082F03AtanUp := by
  have hBridge1 : q11EdgeS003G000082F03AtanRatio = N3.frac (1061259268550000000000) (29675886782604526029549) := rfl
  have hInt2 : 0 < (29675886782604526029549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((39320371938 : Int)-1) * 29675886782604526029549 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3465398183335467633586 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (39320371938 : Int) * 29675886782604526029549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26210488599269058395962 rfl
  have hBridge5 : (rup q11EdgeS003G000082F03AtanRatio) = N3.frac (39320371938) 1099511627776 := root129_rup_cert (39320371938 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F03AtanUp = N3.frac (19660185969) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (39320371938 : Int) * 549755813888 = (19660185969 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082F03AtanRatio) = q11EdgeS003G000082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082F03AtanH0 : Rat := ((116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169 : Rat) / (45 * 2 ^ 400))
def q11EdgeS003G000082F03AtanH1 : Rat := ((32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879 : Rat) / (45 * 2 ^ 320))
def q11EdgeS003G000082F03AtanH2 : Rat := ((15887111917469950147218216422383187400886548945413730389275896199540150169 : Rat) / (45 * 2 ^ 240))
def q11EdgeS003G000082F03AtanH3 : Rat := ((13140444655647347160119181012414222669412925727389 : Rat) / (63 * 2 ^ 160))
def q11EdgeS003G000082F03AtanH4 : Rat := ((1207660835537958615234565 : Rat) / (9 * 2 ^ 80))
def q11EdgeS003G000082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F03AtanP1 : Rat := ((1546091649264017131969 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G000082F03AtanP2 : Rat := ((2390399387923928566930108699735136361816961 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G000082F03AtanP3 : Rat := ((3695776532075003795263307300710858398658932360842728124959526209 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G000082F03AtanP4 : Rat := ((5714009233787092329896684612169998394503267991704803914110611214152955794905267275521 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G000082F03AtanP5 : Rat := ((8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G000082F03AtanP6 : Rat := ((13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G000082F03AtanH6_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 6 0 = q11EdgeS003G000082F03AtanH6 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082F03AtanH5_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 5 1 = q11EdgeS003G000082F03AtanH5 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1546091649264017131969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH6)) = q11EdgeS003G000082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F03AtanDown ^ 2) 5 0 q11EdgeS003G000082F03AtanH6 q11EdgeS003G000082F03AtanH5 q11EdgeS003G000082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ea371203b9dfc305 : q11EdgeS003G000082F03AtanH4 = N3.frac (1207660835537958615234565) (((9 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanH4_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 4 2 = q11EdgeS003G000082F03AtanH4 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH4 = N3.frac (1207660835537958615234565) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea371203b9dfc305
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1546091649264017131969 : Int) * (1 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (-140553786296728830179 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH5) = N3.frac (-140553786296728830179) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 80 : Nat) : Int) + (-140553786296728830179 : Int) * 9) * (((9 * 2 ^ 80 : Nat) : Int) : Int) = (1207660835537958615234565 : Int) * 9 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH5)) = N3.frac (1207660835537958615234565) (((9 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1207660835537958615234565 : Int) * ((9 * 2 ^ 80 : Nat) : Int) = (1207660835537958615234565 : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH5)) = q11EdgeS003G000082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F03AtanDown ^ 2) 4 1 q11EdgeS003G000082F03AtanH5 q11EdgeS003G000082F03AtanH4 q11EdgeS003G000082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3b324c6fc39c5a46 : q11EdgeS003G000082F03AtanH3 = N3.frac (13140444655647347160119181012414222669412925727389) (((63 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanH3_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 3 3 = q11EdgeS003G000082F03AtanH3 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH3 = N3.frac (13140444655647347160119181012414222669412925727389) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b324c6fc39c5a46
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F03AtanH4 = N3.frac (1207660835537958615234565) (((9 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ea371203b9dfc305
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1546091649264017131969 : Int) * (1207660835537958615234565 : Int) * (((9 * 2 ^ 160 : Nat) : Int) : Int) = (-1867154332968443387711783147474929641495308485 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((9 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH4) = N3.frac (-1867154332968443387711783147474929641495308485) (((9 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 160 : Nat) : Int) + (-1867154332968443387711783147474929641495308485 : Int) * 7) * (((63 * 2 ^ 160 : Nat) : Int) : Int) = (13140444655647347160119181012414222669412925727389 : Int) * 7 * ((9 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH4)) = N3.frac (13140444655647347160119181012414222669412925727389) (((63 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (13140444655647347160119181012414222669412925727389 : Int) * ((63 * 2 ^ 160 : Nat) : Int) = (13140444655647347160119181012414222669412925727389 : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH4)) = q11EdgeS003G000082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F03AtanDown ^ 2) 3 2 q11EdgeS003G000082F03AtanH4 q11EdgeS003G000082F03AtanH3 q11EdgeS003G000082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ea939189e0ad0de : q11EdgeS003G000082F03AtanH2 = N3.frac (15887111917469950147218216422383187400886548945413730389275896199540150169) (((45 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanH2_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 2 4 = q11EdgeS003G000082F03AtanH2 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH2 = N3.frac (15887111917469950147218216422383187400886548945413730389275896199540150169) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ea939189e0ad0de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F03AtanH3 = N3.frac (13140444655647347160119181012414222669412925727389) (((63 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3b324c6fc39c5a46
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1546091649264017131969 : Int) * (13140444655647347160119181012414222669412925727389 : Int) * (((9 * 2 ^ 240 : Nat) : Int) : Int) = (-2902333107101763806292216860615848312161225293368046763711922418685563 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((63 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH3) = N3.frac (-2902333107101763806292216860615848312161225293368046763711922418685563) (((9 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 240 : Nat) : Int) + (-2902333107101763806292216860615848312161225293368046763711922418685563 : Int) * 5) * (((45 * 2 ^ 240 : Nat) : Int) : Int) = (15887111917469950147218216422383187400886548945413730389275896199540150169 : Int) * 5 * ((9 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH3)) = N3.frac (15887111917469950147218216422383187400886548945413730389275896199540150169) (((45 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (15887111917469950147218216422383187400886548945413730389275896199540150169 : Int) * ((45 * 2 ^ 240 : Nat) : Int) = (15887111917469950147218216422383187400886548945413730389275896199540150169 : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH3)) = q11EdgeS003G000082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F03AtanDown ^ 2) 2 3 q11EdgeS003G000082F03AtanH3 q11EdgeS003G000082F03AtanH2 q11EdgeS003G000082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_e4ce3283ea646eec : q11EdgeS003G000082F03AtanH1 = N3.frac (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879) (((45 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanH1_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 1 5 = q11EdgeS003G000082F03AtanH1 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH1 = N3.frac (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4ce3283ea646eec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F03AtanH2 = N3.frac (15887111917469950147218216422383187400886548945413730389275896199540150169) (((45 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ea939189e0ad0de
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1546091649264017131969 : Int) * (15887111917469950147218216422383187400886548945413730389275896199540150169 : Int) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (-24562931066523136854781341455931265541941853554440647505315256904589903845761576065282950652761 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH2) = N3.frac (-24562931066523136854781341455931265541941853554440647505315256904589903845761576065282950652761) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 320 : Nat) : Int) + (-24562931066523136854781341455931265541941853554440647505315256904589903845761576065282950652761 : Int) * 3) * (((45 * 2 ^ 320 : Nat) : Int) : Int) = (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879 : Int) * 3 * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH2)) = N3.frac (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879) (((45 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879 : Int) * ((45 * 2 ^ 320 : Nat) : Int) = (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879 : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH2)) = q11EdgeS003G000082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F03AtanDown ^ 2) 1 4 q11EdgeS003G000082F03AtanH2 q11EdgeS003G000082F03AtanH1 q11EdgeS003G000082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0b753d6461f88880 : q11EdgeS003G000082F03AtanH0 = N3.frac (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169) (((45 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanH0_exact : hsum (-q11EdgeS003G000082F03AtanDown ^ 2) 0 6 = q11EdgeS003G000082F03AtanH0 := by
  have hBridge1 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge8 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (-1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F03AtanH0 = N3.frac (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b753d6461f88880
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F03AtanH1 = N3.frac (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879) (((45 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e4ce3283ea646eec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-1546091649264017131969 : Int) * (32015242607747128099070544251087350453498625981795350901700308860428705982863846674279148353395879 : Int) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (-49498499244999389990295338349604167693470571739856116789739302780394402470873996116513078423979608981677919835243755751 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((45 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH1) = N3.frac (-49498499244999389990295338349604167693470571739856116789739302780394402470873996116513078423979608981677919835243755751) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 400 : Nat) : Int) + (-49498499244999389990295338349604167693470571739856116789739302780394402470873996116513078423979608981677919835243755751 : Int) * 1) * (((45 * 2 ^ 400 : Nat) : Int) : Int) = (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169 : Int) * 1 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH1)) = N3.frac (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169) (((45 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169 : Int) * ((45 * 2 ^ 400 : Nat) : Int) = (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169 : Int) * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F03AtanDown ^ 2)) * q11EdgeS003G000082F03AtanH1)) = q11EdgeS003G000082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F03AtanDown ^ 2) 0 5 q11EdgeS003G000082F03AtanH1 q11EdgeS003G000082F03AtanH0 q11EdgeS003G000082F03AtanH1_exact hBridge33
theorem q11EdgeS003G000082F03AtanP0_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F03AtanP0 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9bb88d6fe51bef82 : q11EdgeS003G000082F03AtanP1 = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanP1_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F03AtanP1 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP1 = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bb88d6fe51bef82
  have hBridge2 : q11EdgeS003G000082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge10 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1546091649264017131969 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03AtanP0 * (q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1546091649264017131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1546091649264017131969 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F03AtanP0 * (q11EdgeS003G000082F03AtanDown ^ 2)) = q11EdgeS003G000082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03AtanDown ^ 2) 0 q11EdgeS003G000082F03AtanP0 q11EdgeS003G000082F03AtanP1 q11EdgeS003G000082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_02cc1c42cf0a6d31 : q11EdgeS003G000082F03AtanP2 = N3.frac (2390399387923928566930108699735136361816961) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanP2_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F03AtanP2 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP2 = N3.frac (2390399387923928566930108699735136361816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02cc1c42cf0a6d31
  have hBridge2 : q11EdgeS003G000082F03AtanP1 = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9bb88d6fe51bef82
  have hBridge3 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge10 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1546091649264017131969 : Int) * (1546091649264017131969 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (2390399387923928566930108699735136361816961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03AtanP1 * (q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (2390399387923928566930108699735136361816961) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2390399387923928566930108699735136361816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (2390399387923928566930108699735136361816961 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F03AtanP1 * (q11EdgeS003G000082F03AtanDown ^ 2)) = q11EdgeS003G000082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03AtanDown ^ 2) 1 q11EdgeS003G000082F03AtanP1 q11EdgeS003G000082F03AtanP2 q11EdgeS003G000082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aae753a4d2baecfd : q11EdgeS003G000082F03AtanP3 = N3.frac (3695776532075003795263307300710858398658932360842728124959526209) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanP3_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F03AtanP3 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP3 = N3.frac (3695776532075003795263307300710858398658932360842728124959526209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aae753a4d2baecfd
  have hBridge2 : q11EdgeS003G000082F03AtanP2 = N3.frac (2390399387923928566930108699735136361816961) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_02cc1c42cf0a6d31
  have hBridge3 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge10 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2390399387923928566930108699735136361816961 : Int) * (1546091649264017131969 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (3695776532075003795263307300710858398658932360842728124959526209 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03AtanP2 * (q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (3695776532075003795263307300710858398658932360842728124959526209) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3695776532075003795263307300710858398658932360842728124959526209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (3695776532075003795263307300710858398658932360842728124959526209 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F03AtanP2 * (q11EdgeS003G000082F03AtanDown ^ 2)) = q11EdgeS003G000082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03AtanDown ^ 2) 2 q11EdgeS003G000082F03AtanP2 q11EdgeS003G000082F03AtanP3 q11EdgeS003G000082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8117ac1fcf9934fe : q11EdgeS003G000082F03AtanP4 = N3.frac (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanP4_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F03AtanP4 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP4 = N3.frac (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8117ac1fcf9934fe
  have hBridge2 : q11EdgeS003G000082F03AtanP3 = N3.frac (3695776532075003795263307300710858398658932360842728124959526209) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_aae753a4d2baecfd
  have hBridge3 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge10 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3695776532075003795263307300710858398658932360842728124959526209 : Int) * (1546091649264017131969 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03AtanP3 * (q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F03AtanP3 * (q11EdgeS003G000082F03AtanDown ^ 2)) = q11EdgeS003G000082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03AtanDown ^ 2) 3 q11EdgeS003G000082F03AtanP3 q11EdgeS003G000082F03AtanP4 q11EdgeS003G000082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6ebbf39b9249667d : q11EdgeS003G000082F03AtanP5 = N3.frac (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanP5_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F03AtanP5 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP5 = N3.frac (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ebbf39b9249667d
  have hBridge2 : q11EdgeS003G000082F03AtanP4 = N3.frac (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8117ac1fcf9934fe
  have hBridge3 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge10 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5714009233787092329896684612169998394503267991704803914110611214152955794905267275521 : Int) * (1546091649264017131969 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03AtanP4 * (q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F03AtanP4 * (q11EdgeS003G000082F03AtanDown ^ 2)) = q11EdgeS003G000082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03AtanDown ^ 2) 4 q11EdgeS003G000082F03AtanP4 q11EdgeS003G000082F03AtanP5 q11EdgeS003G000082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_496ce5d0dc8ca158 : q11EdgeS003G000082F03AtanP6 = N3.frac (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanP6_exact : (q11EdgeS003G000082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F03AtanP6 := by
  have hBridge1 : q11EdgeS003G000082F03AtanP6 = N3.frac (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_496ce5d0dc8ca158
  have hBridge2 : q11EdgeS003G000082F03AtanP5 = N3.frac (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6ebbf39b9249667d
  have hBridge3 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (39320371937 : Int) * (39320371937 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1546091649264017131969 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F03AtanDown ^ 2) = (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanDown) := pow_two q11EdgeS003G000082F03AtanDown
  have hBridge10 : (q11EdgeS003G000082F03AtanDown ^ 2) = N3.frac (1546091649264017131969) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8834381960175708425194068440973958951471768194767886034356630072770644545359462731450927472263444940230849 : Int) * (1546091649264017131969 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F03AtanP5 * (q11EdgeS003G000082F03AtanDown ^ 2)) = N3.frac (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F03AtanP5 * (q11EdgeS003G000082F03AtanDown ^ 2)) = q11EdgeS003G000082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F03AtanDown ^ 2) 5 q11EdgeS003G000082F03AtanP5 q11EdgeS003G000082F03AtanP6 q11EdgeS003G000082F03AtanP5_exact hBridge19
def q11EdgeS003G000082F03AtanSeries : QI := ⟨((71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Rat) / (585 * 2 ^ 520)), ((71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS003G000082F03AtanShifted : QI := ⟨((71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Rat) / (585 * 2 ^ 520)), ((71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Rat) / (585 * 2 ^ 520))⟩
def q11EdgeS003G000082F03AtanPositive : QI := ⟨((58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991 : Rat) / (11157989501953125 * 2 ^ 520)), ((58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737 : Rat) / (11157989501953125 * 2 ^ 520))⟩
def q11EdgeS003G000082F03AtanValue : QI := ⟨((1687805203625 : Rat) / 1099511627776), ((1687805203627 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4a7698dbab0e2ceb : q11EdgeS003G000082F03AtanSeries.lo = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ce468f8dd1893941 : q11EdgeS003G000082F03AtanSeries.hi = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanSeries_exact : atser q11EdgeS003G000082F03AtanRatio = q11EdgeS003G000082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082F03AtanRatio q11EdgeS003G000082F03AtanDown q11EdgeS003G000082F03AtanUp q11EdgeS003G000082F03AtanH0 q11EdgeS003G000082F03AtanP6 q11EdgeS003G000082F03AtanSeries
    q11EdgeS003G000082F03AtanDown_exact q11EdgeS003G000082F03AtanUp_exact q11EdgeS003G000082F03AtanH0_exact q11EdgeS003G000082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03AtanDown = N3.frac (39320371937) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G000082F03AtanUp = N3.frac (19660185969) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G000082F03AtanH0 = N3.frac (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169) (((45 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b753d6461f88880
  have hBridge7 : q11EdgeS003G000082F03AtanP6 = N3.frac (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_496ce5d0dc8ca158
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (39320371937 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 39320371937 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((45 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (39320371937 : Int) * (116151746014665887144526067401785930177143290105575201960589931741548748588286979762217527819182222805633964818938393446169 : Int) * (((45 * 2 ^ 440 : Nat) : Int) : Int) = (4567129854428620139308831843830153992618786463095108938414287732015138950908347725944785013750889483895931155760630491792608267759353 : Int) * 1099511627776 * ((45 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanH0) = N3.frac (4567129854428620139308831843830153992618786463095108938414287732015138950908347725944785013750889483895931155760630491792608267759353) (((45 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (39320371937 : Int) * (13658764175036341556695753334646814893355936872577544781358322705748842293860468366624367896683608075354245300999494377757911681 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) = N3.frac (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) / (13 : Rat)) = N3.frac (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((4567129854428620139308831843830153992618786463095108938414287732015138950908347725944785013750889483895931155760630491792608267759353 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanH0) - ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) / (13 : Rat))) = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((4567129854428620139308831843830153992618786463095108938414287732015138950908347725944785013750889483895931155760630491792608267759353 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (537067687562199920501046593866720790139146427956841636677282592860516687101749867756693022865121858334065648267234636782381467441316896097 : Int) * ((45 * 2 ^ 440 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (71777175633170301242211960033296221117515436011907182989348064623585728993477293979904990941324482658156013023718739638515018268860077983041862751208721558029 : Int) * ((45 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanH0) + ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) / (13 : Rat))) = N3.frac (71777175633170301242211960033296221117515436011907182989348064623585728993477293979904990941324482658156013023718739638515018268860077983041862751208721558029) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((19660185969 : Int) * 1099511627776 - (39320371937 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS003G000082F03AtanUp - q11EdgeS003G000082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((71777175633170301242211960033296221117515436011907182989348064623585728993477293979904990941324482658156013023718739638515018268860077983041862751208721558029 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 520 : Nat) : Int)) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanH0) + ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F03AtanUp - q11EdgeS003G000082F03AtanDown)) = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082F03AtanSeries.lo = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a7698dbab0e2ceb
  have hBridge52 : q11EdgeS003G000082F03AtanSeries.hi = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce468f8dd1893941
  have hInt53 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanH0) - ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) / (13 : Rat))) = q11EdgeS003G000082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanH0) + ((q11EdgeS003G000082F03AtanDown * q11EdgeS003G000082F03AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F03AtanUp - q11EdgeS003G000082F03AtanDown)) = q11EdgeS003G000082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f2506c1c8dbd3bc3 : q11EdgeS003G000082F03AtanShifted.lo = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_67c6d75a10d4c822 : q11EdgeS003G000082F03AtanShifted.hi = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanShifted_exact : atanS q11EdgeS003G000082F03AtanReduced = q11EdgeS003G000082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082F03AtanReduced q11EdgeS003G000082F03AtanRatio q11EdgeS003G000082F03AtanIndex q11EdgeS003G000082F03AtanSeries q11EdgeS003G000082F03AtanShifted
    q11EdgeS003G000082F03AtanIndex_exact q11EdgeS003G000082F03AtanRatio_exact q11EdgeS003G000082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03AtanSeries.lo = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4a7698dbab0e2ceb
  have hBridge5 : q11EdgeS003G000082F03AtanSeries.hi = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce468f8dd1893941
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082F03AtanSeries.lo) = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 520 : Nat) : Int) + (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * 1) * (((585 * 2 ^ 520 : Nat) : Int) : Int) = (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * 1 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082F03AtanSeries.hi) = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082F03AtanShifted.lo = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2506c1c8dbd3bc3
  have hBridge17 : q11EdgeS003G000082F03AtanShifted.hi = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67c6d75a10d4c822
  have hInt18 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082F03AtanSeries.lo) = q11EdgeS003G000082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) = (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082F03AtanSeries.hi) = q11EdgeS003G000082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_44cdb776f3c8866c : q11EdgeS003G000082F03AtanPositive.lo = N3.frac (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abece6ef1b433483 : q11EdgeS003G000082F03AtanPositive.hi = N3.frac (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G000082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F03AtanPositive_exact : atanP q11EdgeS003G000082F03AtanMagnitude = q11EdgeS003G000082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082F03AtanMagnitude q11EdgeS003G000082F03AtanReduced q11EdgeS003G000082F03AtanShifted q11EdgeS003G000082F03AtanPositive
    q11EdgeS003G000082F03AtanReduced_exact q11EdgeS003G000082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03AtanMagnitude = N3.frac (29675886782604526029549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (29675886782604526029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28614627514054526029548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082F03AtanShifted.lo = N3.frac (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2506c1c8dbd3bc3
  have hBridge24 : q11EdgeS003G000082F03AtanShifted.hi = N3.frac (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989) (((585 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67c6d75a10d4c822
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (71777175634996524144146815488654455496944438300770112902807072746838335814858136447114553829094861728448155826847238393221041143253915048814246398112901310989 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991 : Int) * 100000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F03AtanShifted.hi) = N3.frac (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((585 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt42 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((585 * 2 ^ 520 : Nat) : Int) - (71777175633170301193875868152698228272421242563902311876824886107469981692521860622458489102166994560053640965857772388449109924808960672627530681490200909299 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) = (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737 : Int) * 200000000000000000000 * ((585 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F03AtanShifted.lo) = N3.frac (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082F03AtanPositive.lo = N3.frac (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44cdb776f3c8866c
  have hBridge46 : q11EdgeS003G000082F03AtanPositive.hi = N3.frac (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abece6ef1b433483
  have hInt47 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F03AtanShifted.hi) = q11EdgeS003G000082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) = (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F03AtanShifted.lo) = q11EdgeS003G000082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082F03AtanValue_exact : atanI q11EdgeS003G000082F03AtanArgument = q11EdgeS003G000082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082F03AtanArgument q11EdgeS003G000082F03AtanMagnitude q11EdgeS003G000082F03AtanPositive q11EdgeS003G000082F03AtanValue
    q11EdgeS003G000082F03AtanMagnitude_exact q11EdgeS003G000082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03AtanArgument = N3.frac (29675886782604526029549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (29675886782604526029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29675886782604526029549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F03AtanPositive.lo = N3.frac (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44cdb776f3c8866c
  have hBridge10 : q11EdgeS003G000082F03AtanPositive.hi = N3.frac (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737) (((11157989501953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abece6ef1b433483
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1687805203625 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) ≤ (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37538971507079943496100773893102280058916683815919694356362645725357169795863299303883422230747017585294206059744813900244088409894409496412422292662320486235230503243350016 rfl
  have hInt13 : (58790369355518095320994897502230232399895320662920949249793027359658801138969446329495664140110081868762332964886754694100165659487956891240032115640959315053725659241749991 : Int) * 1099511627776 < ((1687805203625 : Int)+1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 759698605304916383053545559780630022018028122784163680591863281367595622071392988250837849466061053371168144547638930563753491692449602311521480133378713764769496756649983 rfl
  have hBridge14 : (rdn q11EdgeS003G000082F03AtanPositive.lo) = N3.frac (1687805203625) 1099511627776 := root129_rdn_cert (1687805203625 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1687805203627 : Int)-1) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) < (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37538972731310426676520783519385261997323749444723608207184060991405420358453760329237099360793979353828730078463310673327753999360929634552905673362088596699720171663654911 rfl
  have hInt17 : (58790369355552927759660491868568909690481491348794445088077305004118104771392383315154594377549179066192443101595144802045154426613181865511158035442142748457997538750259737 : Int) * 1099511627776 ≤ (1687805203627 : Int) * ((11157989501953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 759697381074433202633535933497648083610962493980249829770448015319345059480931962897160719419099284836644125829142157480087902225929464171038099433610603300279828336345088 rfl
  have hBridge18 : (rup q11EdgeS003G000082F03AtanPositive.hi) = N3.frac (1687805203627) 1099511627776 := root129_rup_cert (1687805203627 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082F03AtanValue.lo = N3.frac (1687805203625) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G000082F03AtanValue.hi = N3.frac (1687805203627) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1687805203625 : Int) * 1099511627776 = (1687805203625 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082F03AtanPositive.lo) = q11EdgeS003G000082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1687805203627 : Int) * 1099511627776 = (1687805203627 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082F03AtanPositive.hi) = q11EdgeS003G000082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082F03 : EV := ⟨⟨((2678272677419 : Rat) / 549755813888), ((5356545354845 : Rat) / 1099511627776)⟩, ⟨((3898828370069 : Rat) / 2199023255552), ((3898828370071 : Rat) / 2199023255552)⟩, ⟨((1687805203625 : Rat) / 1099511627776), ((1687805203627 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G000082F03AtU_exact : edge q11EdgeS003G000082F03U q11EdgeS003G000082Y = q11EdgeS003G000082F03 := by
  refine q11Edge082_exact q11EdgeS003G000082F03U q11EdgeS003G000082Y q11EdgeS003G000082F03LogArgument q11EdgeS003G000082F03AtanArgument q11EdgeS003G000082F03LogValue q11EdgeS003G000082F03AtanValue q11EdgeS003G000082F03
    q11EdgeS003G000082F03LogArgument_exact q11EdgeS003G000082F03AtanArgument_exact q11EdgeS003G000082F03LogValue_exact q11EdgeS003G000082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F03U = N3.frac (29675886782604526029549) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (29675886782604526029549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29675886782604526029549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082F03LogValue.lo = N3.frac (3898828370069) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G000082F03LogValue.hi = N3.frac (3898828370071) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3898828370069 : Int) * (2199023255552 : Int) = (3898828370069 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) = N3.frac (3898828370069) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3898828370071 : Int) * (2199023255552 : Int) = (3898828370071 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) = N3.frac (3898828370071) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082F03AtanValue.lo = N3.frac (1687805203625) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G000082F03AtanValue.hi = N3.frac (1687805203627) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3898828370069 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699805114517 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) - (1 : Rat)) = N3.frac (1699805114517) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29675886782604526029549 : Int) * (1699805114517 : Int) * (11089572776987986062221256949760000 : Int) = (50443224130898613051180045270862833 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) - (1 : Rat))) = N3.frac (50443224130898613051180045270862833) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (1687805203625 : Int) * (8663728732021864111110356992 : Int) = (2798748306021798919521484375 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.lo) = N3.frac (2798748306021798919521484375) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50443224130898613051180045270862833 : Int) * 8663728732021864111110356992 + (2798748306021798919521484375 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (54025621962606515668167545270862833 : Int) * 11089572776987986062221256949760000 * 8663728732021864111110356992 := rfl
  have hBridge57 : ((q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.lo)) = N3.frac (54025621962606515668167545270862833) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3898828370071 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1699805114519 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) - (1 : Rat)) = N3.frac (1699805114519) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29675886782604526029549 : Int) * (1699805114519 : Int) * (11089572776987986062221256949760000 : Int) = (50443224130957964824745254322921931 : Int) * 5042953842797936005000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) - (1 : Rat))) = N3.frac (50443224130957964824745254322921931) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (1687805203627 : Int) * (8663728732021864111110356992 : Int) = (2798748306025115354735703125 : Int) * 1008590768559587201 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.hi) = N3.frac (2798748306025115354735703125) (8663728732021864111110356992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8663728732021864111110356992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (11089572776987986062221256949760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((50443224130957964824745254322921931 : Int) * 8663728732021864111110356992 + (2798748306025115354735703125 : Int) * 11089572776987986062221256949760000) * (11089572776987986062221256949760000 : Int) = (54025621962670112478806954322921931 : Int) * 11089572776987986062221256949760000 * 8663728732021864111110356992 := rfl
  have hBridge77 : ((q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.hi)) = N3.frac (54025621962670112478806954322921931) (11089572776987986062221256949760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5356545354838 : Int) * 11089572776987986062221256949760000 ≤ (54025621962606515668167545270862833 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3369003566584813442011596909969408 rfl
  have hInt80 : (54025621962606515668167545270862833 : Int) * 1099511627776 < ((5356545354838 : Int)+1) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7720569210403172620209660039790591 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.lo))) = N3.frac (5356545354838) 1099511627776 := root129_rdn_cert (5356545354838 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (11089572776987986062221256949760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5356545354845 : Int)-1) * 11089572776987986062221256949760000 < (54025621962670112478806954322921931 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6756999692155579272892021741715455 rfl
  have hInt84 : (54025621962670112478806954322921931 : Int) * 1099511627776 ≤ (5356545354845 : Int) * 11089572776987986062221256949760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4332573084832406789329235208044544 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.hi))) = N3.frac (5356545354845) 1099511627776 := root129_rup_cert (5356545354845 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082F03.g.lo = N3.frac (2678272677419) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5356545354838 : Int) * 549755813888 = (2678272677419 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.lo))) = q11EdgeS003G000082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082F03.g.hi = N3.frac (5356545354845) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5356545354845 : Int) * 1099511627776 = (5356545354845 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F03AtanValue.hi))) = q11EdgeS003G000082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082F03.l.lo = N3.frac (3898828370069) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3898828370069 : Int) * 2199023255552 = (3898828370069 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.lo) = q11EdgeS003G000082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082F03.l.hi = N3.frac (3898828370071) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3898828370071 : Int) * 2199023255552 = (3898828370071 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F03LogValue.hi) = q11EdgeS003G000082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082F03.a.lo = N3.frac (1687805203625) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1687805203625 : Int) * 1099511627776 = (1687805203625 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G000082F03AtanValue.lo = q11EdgeS003G000082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082F03.a.hi = N3.frac (1687805203627) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1687805203627 : Int) * 1099511627776 = (1687805203627 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G000082F03AtanValue.hi = q11EdgeS003G000082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082F03_exact : edge (q11EdgeS003G000082X + frequencyEdge 3) q11EdgeS003G000082Y = q11EdgeS003G000082F03 := by
  rw [q11EdgeS003G000082F03U_exact]
  exact q11EdgeS003G000082F03AtU_exact

end Li2Lean.P0.Q11Data
end
