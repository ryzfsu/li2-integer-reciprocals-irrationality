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
def q11EdgeS003G000082F04U : Rat := ((34718840625402462034549 : Rat) / 5042953842797936005000)
def q11EdgeS003G000082F04LogArgument : Rat := ((1206524165607179702114504425195503320469633401 : Rat) / 25431383460590469848806464288075360025000000)
def q11EdgeS003G000082F04AtanArgument : Rat := ((34718840625402462034549 : Rat) / 1061259268550000000000)
theorem q11EdgeS003G000082F04U_exact : q11EdgeS003G000082X + frequencyEdge 4 = q11EdgeS003G000082F04U := by
  have hBridge1 : q11EdgeS003G000082X = N3.frac (12025548332811750012049) (5042953842797936005000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12025548332811750012049 : Int) * 2 + (9 : Int) * 5042953842797936005000) * (5042953842797936005000 : Int) = (34718840625402462034549 : Int) * 5042953842797936005000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G000082X + frequencyEdge 4) = N3.frac (34718840625402462034549) (5042953842797936005000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G000082F04U = N3.frac (34718840625402462034549) (5042953842797936005000) := rfl
  have hInt9 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34718840625402462034549 : Int) * 5042953842797936005000 = (34718840625402462034549 : Int) * 5042953842797936005000 := rfl
  have hBridge12 : (q11EdgeS003G000082X + frequencyEdge 4) = q11EdgeS003G000082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G000082F04LogArgument_exact : q11EdgeS003G000082F04U ^ 2 + q11EdgeS003G000082Y ^ 2 = q11EdgeS003G000082F04LogArgument := by
  have hBridge1 : q11EdgeS003G000082F04U = N3.frac (34718840625402462034549) (5042953842797936005000) := rfl
  have hInt2 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34718840625402462034549 : Int) * (34718840625402462034549 : Int) * (25431383460590469848806464288075360025000000 : Int) = (1205397894372096421095401925195503320469633401 : Int) * 5042953842797936005000 * 5042953842797936005000 := rfl
  have hBridge6 : (q11EdgeS003G000082F04U * q11EdgeS003G000082F04U) = N3.frac (1205397894372096421095401925195503320469633401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04U ^ 2) = (q11EdgeS003G000082F04U * q11EdgeS003G000082F04U) := pow_two q11EdgeS003G000082F04U
  have hBridge8 : (q11EdgeS003G000082F04U ^ 2) = N3.frac (1205397894372096421095401925195503320469633401) (25431383460590469848806464288075360025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1205397894372096421095401925195503320469633401 : Int) * 1017255338423618793952258571523014401 + (45050849403331240764100000000000000 : Int) * 25431383460590469848806464288075360025000000) * (25431383460590469848806464288075360025000000 : Int) = (1206524165607179702114504425195503320469633401 : Int) * 25431383460590469848806464288075360025000000 * 1017255338423618793952258571523014401 := rfl
  have hBridge21 : ((q11EdgeS003G000082F04U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = N3.frac (1206524165607179702114504425195503320469633401) (25431383460590469848806464288075360025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G000082F04LogArgument = N3.frac (1206524165607179702114504425195503320469633401) (25431383460590469848806464288075360025000000) := rfl
  have hInt23 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1206524165607179702114504425195503320469633401 : Int) * 25431383460590469848806464288075360025000000 = (1206524165607179702114504425195503320469633401 : Int) * 25431383460590469848806464288075360025000000 := rfl
  have hBridge26 : ((q11EdgeS003G000082F04U ^ 2) + (q11EdgeS003G000082Y ^ 2)) = q11EdgeS003G000082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G000082F04AtanArgument_exact : q11EdgeS003G000082F04U / q11EdgeS003G000082Y = q11EdgeS003G000082F04AtanArgument := by
  have hBridge1 : q11EdgeS003G000082F04U = N3.frac (34718840625402462034549) (5042953842797936005000) := rfl
  have hBridge2 : q11EdgeS003G000082Y = N3.frac (212251853710000000) (1008590768559587201) := rfl
  have hInt3 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (212251853710000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (34718840625402462034549 : Int) * 1008590768559587201 * (1061259268550000000000 : Int) = (34718840625402462034549 : Int) * 5042953842797936005000 * (212251853710000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G000082F04U / q11EdgeS003G000082Y) = N3.frac (34718840625402462034549) (1061259268550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G000082F04AtanArgument = N3.frac (34718840625402462034549) (1061259268550000000000) := rfl
  have hInt10 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (34718840625402462034549 : Int) * 1061259268550000000000 = (34718840625402462034549 : Int) * 1061259268550000000000 := rfl
  have hBridge13 : (q11EdgeS003G000082F04U / q11EdgeS003G000082Y) = q11EdgeS003G000082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G000082F04LogK : Int := 6
def q11EdgeS003G000082F04LogDown : Rat := ((203763269157 : Rat) / 274877906944)
def q11EdgeS003G000082F04LogUp : Rat := ((815053076629 : Rat) / 1099511627776)
def q11EdgeS003G000082F04LogY : Rat := ((-71114637787 : Rat) / 478641176101)
theorem q11EdgeS003G000082F04LogK_exact : logRed q11EdgeS003G000082F04LogArgument = q11EdgeS003G000082F04LogK := by
  have hBridge1 : q11EdgeS003G000082F04LogArgument = N3.frac (1206524165607179702114504425195503320469633401) (25431383460590469848806464288075360025000000) := rfl
  have hInt2 : (25431383460590469848806464288075360025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5515245006732714479699978136160667228073399 : Int) * 1206524165607179702114504425195503320469633401 + (261656090797384111470099362573579143110244522 : Int) * 25431383460590469848806464288075360025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G000082F04LogArgument.num = (1206524165607179702114504425195503320469633401 : Int) ∧ q11EdgeS003G000082F04LogArgument.den = (25431383460590469848806464288075360025000000 : Nat) := N3.canonical hInt2 (-5515245006732714479699978136160667228073399) (261656090797384111470099362573579143110244522) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 1206524165607179702114504425195503320469633401 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1206524165607179702114504425195503320469633401 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1206524165607179702114504425195503320469633401 = 149 := N3.log2 hInt5 hInt6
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
  have hInt21 : (1206524165607179702114504425195503320469633401 : Int) * 1 * (813804270738895035161806857218411520800000000 : Int) = (1206524165607179702114504425195503320469633401 : Int) * 25431383460590469848806464288075360025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS003G000082F04LogArgument / pow2z (5 : Int)) = N3.frac (1206524165607179702114504425195503320469633401) (813804270738895035161806857218411520800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (813804270738895035161806857218411520800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813804270738895035161806857218411520799999999 rfl
  have hInt41 : (4 : Int) * 813804270738895035161806857218411520800000000 < (1206524165607179702114504425195503320469633401 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 364355413865958965696285846712863878208900202 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G000082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS003G000082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G000082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1206524165607179702114504425195503320469633401 : Int) - (Nat.log2 25431383460590469848806464288075360025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G000082F04LogArgument (5) he hBridge42
theorem q11EdgeS003G000082F04LogDown_exact : rdn (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK) = q11EdgeS003G000082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogArgument = N3.frac (1206524165607179702114504425195503320469633401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1627608541477790070323613714436823041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206524165607179702114504425195503320469633401 : Int) * 1 * (1627608541477790070323613714436823041600000000 : Int) = (1206524165607179702114504425195503320469633401 : Int) * 25431383460590469848806464288075360025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK) = N3.frac (1206524165607179702114504425195503320469633401) (1627608541477790070323613714436823041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1627608541477790070323613714436823041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (815053076628 : Int) * 1627608541477790070323613714436823041600000000 ≤ (1206524165607179702114504425195503320469633401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 345803116895712135515442535098769786688946176 rfl
  have hInt18 : (1206524165607179702114504425195503320469633401 : Int) * 1099511627776 < ((815053076628 : Int)+1) * 1627608541477790070323613714436823041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1281805424582077934808171179338053254911053823 rfl
  have hBridge19 : (rdn (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK)) = N3.frac (815053076628) 1099511627776 := root129_rdn_cert (815053076628 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F04LogDown = N3.frac (203763269157) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815053076628 : Int) * 274877906944 = (203763269157 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK)) = q11EdgeS003G000082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F04LogUp_exact : rup (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK) = q11EdgeS003G000082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G000082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS003G000082F04LogK]
  have hBridge8 : pow2z q11EdgeS003G000082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogArgument = N3.frac (1206524165607179702114504425195503320469633401) (25431383460590469848806464288075360025000000) := rfl
  have hInt10 : (25431383460590469848806464288075360025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1627608541477790070323613714436823041600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1206524165607179702114504425195503320469633401 : Int) * 1 * (1627608541477790070323613714436823041600000000 : Int) = (1206524165607179702114504425195503320469633401 : Int) * 25431383460590469848806464288075360025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK) = N3.frac (1206524165607179702114504425195503320469633401) (1627608541477790070323613714436823041600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1627608541477790070323613714436823041600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((815053076629 : Int)-1) * 1627608541477790070323613714436823041600000000 < (1206524165607179702114504425195503320469633401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 345803116895712135515442535098769786688946175 rfl
  have hInt18 : (1206524165607179702114504425195503320469633401 : Int) * 1099511627776 ≤ (815053076629 : Int) * 1627608541477790070323613714436823041600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1281805424582077934808171179338053254911053824 rfl
  have hBridge19 : (rup (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK)) = N3.frac (815053076629) 1099511627776 := root129_rup_cert (815053076629 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G000082F04LogUp = N3.frac (815053076629) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (815053076629 : Int) * 1099511627776 = (815053076629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G000082F04LogArgument / pow2z q11EdgeS003G000082F04LogK)) = q11EdgeS003G000082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G000082F04LogY_exact : logCoordinate q11EdgeS003G000082F04LogDown = q11EdgeS003G000082F04LogY := by
  have hBridge1 : q11EdgeS003G000082F04LogDown = N3.frac (203763269157) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((203763269157 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-71114637787 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G000082F04LogDown - (1 : Rat)) = N3.frac (-71114637787) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((203763269157 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (478641176101 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G000082F04LogDown + (1 : Rat)) = N3.frac (478641176101) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-71114637787 : Int) * 274877906944 * (478641176101 : Int) = (-71114637787 : Int) * 274877906944 * (478641176101 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G000082F04LogDown - (1 : Rat)) / (q11EdgeS003G000082F04LogDown + (1 : Rat))) = N3.frac (-71114637787) (478641176101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G000082F04LogDown = ((q11EdgeS003G000082F04LogDown - (1 : Rat)) / (q11EdgeS003G000082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G000082F04LogDown = N3.frac (-71114637787) (478641176101) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt23 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-71114637787 : Int) * 478641176101 = (-71114637787 : Int) * 478641176101 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G000082F04LogDown = q11EdgeS003G000082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G000082F04LogH0 : Rat := ((2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508 : Rat) / 2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465)
def q11EdgeS003G000082F04LogH1 : Rat := ((3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347 : Rat) / 9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465)
def q11EdgeS003G000082F04LogH2 : Rat := ((8466537202756113106092629841773504017242774411717234981046100045307791968 : Rat) / 41664251178516278696864946780979132923308779872583768418817371463490872465)
def q11EdgeS003G000082F04LogH3 : Rat := ((5286899581156614138213275205382031070340331417855 : Rat) / 36372525957556653513455962281551095584783383329893)
def q11EdgeS003G000082F04LogH4 : Rat := ((2565586755421019303500532 : Rat) / 22680640170475500862657899)
def q11EdgeS003G000082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F04LogP1 : Rat := ((5057291707576208257369 : Rat) / 229097375459348493562201)
def q11EdgeS003G000082F04LogP2 : Rat := ((25576199415519080332326346633626219742802161 : Rat) / 52485607442361693381610335182613413542255964401)
def q11EdgeS003G000082F04LogP3 : Rat := ((129346301215420109360279122460704534034601045342285923570737374409 : Rat) / 12024314914434712466627690268680846442513356384584060149730843135206601)
def q11EdgeS003G000082F04LogP4 : Rat := ((654141976542398546409235669111484311891002224399148196782950277621223030673568386269921 : Rat) / 2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801)
def q11EdgeS003G000082F04LogP5 : Rat := ((3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849 : Rat) / 631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001)
def q11EdgeS003G000082F04LogP6 : Rat := ((16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281 : Rat) / 144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201)
theorem q11EdgeS003G000082F04LogH6_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 6 0 = q11EdgeS003G000082F04LogH6 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G000082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G000082F04LogH5_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 5 1 = q11EdgeS003G000082F04LogH5 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5057291707576208257369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 229097375459348493562201 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH6)) = q11EdgeS003G000082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 5 0 q11EdgeS003G000082F04LogH6 q11EdgeS003G000082F04LogH5 q11EdgeS003G000082F04LogH6_exact hBridge32
theorem q11EdgeS003G000082F04LogH4_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 4 2 = q11EdgeS003G000082F04LogH4 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH4 = N3.frac (2565586755421019303500532) (22680640170475500862657899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2520071130052833429184211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5057291707576208257369 : Int) * (1 : Int) * (2520071130052833429184211 : Int) = (5057291707576208257369 : Int) * 229097375459348493562201 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH5) = N3.frac (5057291707576208257369) (2520071130052833429184211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2520071130052833429184211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22680640170475500862657899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2520071130052833429184211 + (5057291707576208257369 : Int) * 9) * (22680640170475500862657899 : Int) = (2565586755421019303500532 : Int) * 9 * 2520071130052833429184211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH5)) = N3.frac (2565586755421019303500532) (22680640170475500862657899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22680640170475500862657899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22680640170475500862657899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2565586755421019303500532 : Int) * 22680640170475500862657899 = (2565586755421019303500532 : Int) * 22680640170475500862657899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH5)) = q11EdgeS003G000082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 4 1 q11EdgeS003G000082F04LogH5 q11EdgeS003G000082F04LogH4 q11EdgeS003G000082F04LogH5_exact hBridge32
theorem q11EdgeS003G000082F04LogH3_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 3 3 = q11EdgeS003G000082F04LogH3 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH3 = N3.frac (5286899581156614138213275205382031070340331417855) (36372525957556653513455962281551095584783383329893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F04LogH4 = N3.frac (2565586755421019303500532) (22680640170475500862657899) := rfl
  have hInt19 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22680640170475500862657899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5196075136793807644779423183078727940683340475699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5057291707576208257369 : Int) * (2565586755421019303500532 : Int) * (5196075136793807644779423183078727940683340475699 : Int) = (12974920623258070490550288900471875665284420308 : Int) * 229097375459348493562201 * 22680640170475500862657899 := rfl
  have hBridge23 : ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH4) = N3.frac (12974920623258070490550288900471875665284420308) (5196075136793807644779423183078727940683340475699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5196075136793807644779423183078727940683340475699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36372525957556653513455962281551095584783383329893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5196075136793807644779423183078727940683340475699 + (12974920623258070490550288900471875665284420308 : Int) * 7) * (36372525957556653513455962281551095584783383329893 : Int) = (5286899581156614138213275205382031070340331417855 : Int) * 7 * 5196075136793807644779423183078727940683340475699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH4)) = N3.frac (5286899581156614138213275205382031070340331417855) (36372525957556653513455962281551095584783383329893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36372525957556653513455962281551095584783383329893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36372525957556653513455962281551095584783383329893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5286899581156614138213275205382031070340331417855 : Int) * 36372525957556653513455962281551095584783383329893 = (5286899581156614138213275205382031070340331417855 : Int) * 36372525957556653513455962281551095584783383329893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH4)) = q11EdgeS003G000082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 3 2 q11EdgeS003G000082F04LogH4 q11EdgeS003G000082F04LogH3 q11EdgeS003G000082F04LogH4_exact hBridge32
theorem q11EdgeS003G000082F04LogH2_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 2 4 = q11EdgeS003G000082F04LogH2 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH2 = N3.frac (8466537202756113106092629841773504017242774411717234981046100045307791968) (41664251178516278696864946780979132923308779872583768418817371463490872465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F04LogH3 = N3.frac (5286899581156614138213275205382031070340331417855) (36372525957556653513455962281551095584783383329893) := rfl
  have hInt19 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36372525957556653513455962281551095584783383329893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8332850235703255739372989356195826584661755974516753683763474292698174493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5057291707576208257369 : Int) * (5286899581156614138213275205382031070340331417855 : Int) * (8332850235703255739372989356195826584661755974516753683763474292698174493 : Int) = (26737393410571473343928097115535486516203687440096259456525150521923495 : Int) * 229097375459348493562201 * 36372525957556653513455962281551095584783383329893 := rfl
  have hBridge23 : ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH3) = N3.frac (26737393410571473343928097115535486516203687440096259456525150521923495) (8332850235703255739372989356195826584661755974516753683763474292698174493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8332850235703255739372989356195826584661755974516753683763474292698174493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (41664251178516278696864946780979132923308779872583768418817371463490872465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8332850235703255739372989356195826584661755974516753683763474292698174493 + (26737393410571473343928097115535486516203687440096259456525150521923495 : Int) * 5) * (41664251178516278696864946780979132923308779872583768418817371463490872465 : Int) = (8466537202756113106092629841773504017242774411717234981046100045307791968 : Int) * 5 * 8332850235703255739372989356195826584661755974516753683763474292698174493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH3)) = N3.frac (8466537202756113106092629841773504017242774411717234981046100045307791968) (41664251178516278696864946780979132923308779872583768418817371463490872465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (41664251178516278696864946780979132923308779872583768418817371463490872465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (41664251178516278696864946780979132923308779872583768418817371463490872465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8466537202756113106092629841773504017242774411717234981046100045307791968 : Int) * 41664251178516278696864946780979132923308779872583768418817371463490872465 = (8466537202756113106092629841773504017242774411717234981046100045307791968 : Int) * 41664251178516278696864946780979132923308779872583768418817371463490872465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH3)) = q11EdgeS003G000082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 2 3 q11EdgeS003G000082F04LogH3 q11EdgeS003G000082F04LogH2 q11EdgeS003G000082F04LogH3_exact hBridge32
theorem q11EdgeS003G000082F04LogH1_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 1 5 = q11EdgeS003G000082F04LogH1 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH1 = N3.frac (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347) (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F04LogH2 = N3.frac (8466537202756113106092629841773504017242774411717234981046100045307791968) (41664251178516278696864946780979132923308779872583768418817371463490872465) := rfl
  have hInt19 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41664251178516278696864946780979132923308779872583768418817371463490872465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5057291707576208257369 : Int) * (8466537202756113106092629841773504017242774411717234981046100045307791968 : Int) * (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) = (42817748387383957002546175829395360096555744988221756070597116047039081634008044131118455012192 : Int) * 229097375459348493562201 * 41664251178516278696864946780979132923308779872583768418817371463490872465 := rfl
  have hBridge23 : ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH2) = N3.frac (42817748387383957002546175829395360096555744988221756070597116047039081634008044131118455012192) (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 + (42817748387383957002546175829395360096555744988221756070597116047039081634008044131118455012192 : Int) * 3) * (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) = (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347 : Int) * 3 * 9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH2)) = N3.frac (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347) (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347 : Int) * 9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 = (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347 : Int) * 9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH2)) = q11EdgeS003G000082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 1 4 q11EdgeS003G000082F04LogH2 q11EdgeS003G000082F04LogH1 q11EdgeS003G000082F04LogH2_exact hBridge32
theorem q11EdgeS003G000082F04LogH0_exact : hsum (q11EdgeS003G000082F04LogY ^ 2) 0 6 = q11EdgeS003G000082F04LogH0 := by
  have hBridge1 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt2 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge6 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge8 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G000082F04LogH0 = N3.frac (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508) (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G000082F04LogH1 = N3.frac (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347) (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465) := rfl
  have hInt19 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5057291707576208257369 : Int) * (3224541280213099576492142945570384296939973578736087732442652382472668025298861782530777533577347 : Int) * (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) = (16307445877158878992844921097228266494305111610016552445907084372826295613540812011461642245953883395392547999444220043 : Int) * 229097375459348493562201 * 9545170595477146858468790309222966810530253501243597929116165799276886830994561215198977235695465 := rfl
  have hBridge23 : ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH1) = N3.frac (16307445877158878992844921097228266494305111610016552445907084372826295613540812011461642245953883395392547999444220043) (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 + (16307445877158878992844921097228266494305111610016552445907084372826295613540812011461642245953883395392547999444220043 : Int) * 1) * (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) = (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508 : Int) * 1 * 2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH1)) = N3.frac (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508) (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508 : Int) * 2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 = (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508 : Int) * 2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G000082F04LogY ^ 2) * q11EdgeS003G000082F04LogH1)) = q11EdgeS003G000082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 0 5 q11EdgeS003G000082F04LogH1 q11EdgeS003G000082F04LogH0 q11EdgeS003G000082F04LogH1_exact hBridge32
theorem q11EdgeS003G000082F04LogP0_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F04LogP0 := by
  have hBridge1 : q11EdgeS003G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G000082F04LogP1_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F04LogP1 := by
  have hBridge1 : q11EdgeS003G000082F04LogP1 = N3.frac (5057291707576208257369) (229097375459348493562201) := rfl
  have hBridge2 : q11EdgeS003G000082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt4 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge8 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge10 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5057291707576208257369 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 1 * 229097375459348493562201 := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogP0 * (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5057291707576208257369 : Int) * 229097375459348493562201 = (5057291707576208257369 : Int) * 229097375459348493562201 := rfl
  have hBridge19 : (q11EdgeS003G000082F04LogP0 * (q11EdgeS003G000082F04LogY ^ 2)) = q11EdgeS003G000082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 0 q11EdgeS003G000082F04LogP0 q11EdgeS003G000082F04LogP1 q11EdgeS003G000082F04LogP0_exact hBridge19
theorem q11EdgeS003G000082F04LogP2_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F04LogP2 := by
  have hBridge1 : q11EdgeS003G000082F04LogP2 = N3.frac (25576199415519080332326346633626219742802161) (52485607442361693381610335182613413542255964401) := rfl
  have hBridge2 : q11EdgeS003G000082F04LogP1 = N3.frac (5057291707576208257369) (229097375459348493562201) := rfl
  have hBridge3 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt4 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge8 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge10 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge9.trans hBridge8
  have hInt11 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (52485607442361693381610335182613413542255964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5057291707576208257369 : Int) * (5057291707576208257369 : Int) * (52485607442361693381610335182613413542255964401 : Int) = (25576199415519080332326346633626219742802161 : Int) * 229097375459348493562201 * 229097375459348493562201 := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogP1 * (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (25576199415519080332326346633626219742802161) (52485607442361693381610335182613413542255964401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (52485607442361693381610335182613413542255964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (52485607442361693381610335182613413542255964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25576199415519080332326346633626219742802161 : Int) * 52485607442361693381610335182613413542255964401 = (25576199415519080332326346633626219742802161 : Int) * 52485607442361693381610335182613413542255964401 := rfl
  have hBridge19 : (q11EdgeS003G000082F04LogP1 * (q11EdgeS003G000082F04LogY ^ 2)) = q11EdgeS003G000082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 1 q11EdgeS003G000082F04LogP1 q11EdgeS003G000082F04LogP2 q11EdgeS003G000082F04LogP1_exact hBridge19
theorem q11EdgeS003G000082F04LogP3_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F04LogP3 := by
  have hBridge1 : q11EdgeS003G000082F04LogP3 = N3.frac (129346301215420109360279122460704534034601045342285923570737374409) (12024314914434712466627690268680846442513356384584060149730843135206601) := rfl
  have hBridge2 : q11EdgeS003G000082F04LogP2 = N3.frac (25576199415519080332326346633626219742802161) (52485607442361693381610335182613413542255964401) := rfl
  have hBridge3 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt4 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge8 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge10 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge9.trans hBridge8
  have hInt11 : (52485607442361693381610335182613413542255964401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12024314914434712466627690268680846442513356384584060149730843135206601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25576199415519080332326346633626219742802161 : Int) * (5057291707576208257369 : Int) * (12024314914434712466627690268680846442513356384584060149730843135206601 : Int) = (129346301215420109360279122460704534034601045342285923570737374409 : Int) * 52485607442361693381610335182613413542255964401 * 229097375459348493562201 := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogP2 * (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (129346301215420109360279122460704534034601045342285923570737374409) (12024314914434712466627690268680846442513356384584060149730843135206601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12024314914434712466627690268680846442513356384584060149730843135206601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12024314914434712466627690268680846442513356384584060149730843135206601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129346301215420109360279122460704534034601045342285923570737374409 : Int) * 12024314914434712466627690268680846442513356384584060149730843135206601 = (129346301215420109360279122460704534034601045342285923570737374409 : Int) * 12024314914434712466627690268680846442513356384584060149730843135206601 := rfl
  have hBridge19 : (q11EdgeS003G000082F04LogP2 * (q11EdgeS003G000082F04LogY ^ 2)) = q11EdgeS003G000082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 2 q11EdgeS003G000082F04LogP2 q11EdgeS003G000082F04LogP3 q11EdgeS003G000082F04LogP2_exact hBridge19
theorem q11EdgeS003G000082F04LogP4_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F04LogP4 := by
  have hBridge1 : q11EdgeS003G000082F04LogP4 = N3.frac (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921) (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801) := rfl
  have hBridge2 : q11EdgeS003G000082F04LogP3 = N3.frac (129346301215420109360279122460704534034601045342285923570737374409) (12024314914434712466627690268680846442513356384584060149730843135206601) := rfl
  have hBridge3 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt4 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge8 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge10 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge9.trans hBridge8
  have hInt11 : (12024314914434712466627690268680846442513356384584060149730843135206601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129346301215420109360279122460704534034601045342285923570737374409 : Int) * (5057291707576208257369 : Int) * (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 : Int) = (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921 : Int) * 12024314914434712466627690268680846442513356384584060149730843135206601 * 229097375459348493562201 := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogP3 * (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921) (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921 : Int) * 2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 = (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921 : Int) * 2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 := rfl
  have hBridge19 : (q11EdgeS003G000082F04LogP3 * (q11EdgeS003G000082F04LogY ^ 2)) = q11EdgeS003G000082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 3 q11EdgeS003G000082F04LogP3 q11EdgeS003G000082F04LogP4 q11EdgeS003G000082F04LogP3_exact hBridge19
theorem q11EdgeS003G000082F04LogP5_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F04LogP5 := by
  have hBridge1 : q11EdgeS003G000082F04LogP5 = N3.frac (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849) (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001) := rfl
  have hBridge2 : q11EdgeS003G000082F04LogP4 = N3.frac (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921) (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801) := rfl
  have hBridge3 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt4 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge8 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge10 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge9.trans hBridge8
  have hInt11 : (2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (654141976542398546409235669111484311891002224399148196782950277621223030673568386269921 : Int) * (5057291707576208257369 : Int) * (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 : Int) = (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849 : Int) * 2754738988593693177047269930511678733197764358223260585603511053182362721787752154458579288801 * 229097375459348493562201 := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogP4 * (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849) (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849 : Int) * 631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 = (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849 : Int) * 631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 := rfl
  have hBridge19 : (q11EdgeS003G000082F04LogP4 * (q11EdgeS003G000082F04LogY ^ 2)) = q11EdgeS003G000082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 4 q11EdgeS003G000082F04LogP4 q11EdgeS003G000082F04LogP5 q11EdgeS003G000082F04LogP4_exact hBridge19
theorem q11EdgeS003G000082F04LogP6_exact : (q11EdgeS003G000082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F04LogP6 := by
  have hBridge1 : q11EdgeS003G000082F04LogP6 = N3.frac (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281) (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201) := rfl
  have hBridge2 : q11EdgeS003G000082F04LogP5 = N3.frac (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849) (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001) := rfl
  have hBridge3 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hInt4 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge8 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge10 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge9.trans hBridge8
  have hInt11 : (631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3308186793545382711019690919976050026212932113312061710246354393563441391621543705135149810986587645471297849 : Int) * (5057291707576208257369 : Int) * (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 : Int) = (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281 : Int) * 631103472362355252984513956304066534792839717535647088504210400568310318134470013779814783853523673595518861636211001 * 229097375459348493562201 := rfl
  have hBridge15 : (q11EdgeS003G000082F04LogP5 * (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281) (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281 : Int) * 144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 = (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281 : Int) * 144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 := rfl
  have hBridge19 : (q11EdgeS003G000082F04LogP5 * (q11EdgeS003G000082F04LogY ^ 2)) = q11EdgeS003G000082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04LogY ^ 2) 5 q11EdgeS003G000082F04LogP5 q11EdgeS003G000082F04LogP6 q11EdgeS003G000082F04LogP5_exact hBridge19
def q11EdgeS003G000082F04LogPositive : QI := ⟨((2121790773585 : Rat) / 549755813888), ((2121790773625 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082F04LogPositive_exact : logPos q11EdgeS003G000082F04LogArgument q11EdgeS003G000082F04LogK = q11EdgeS003G000082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G000082F04LogArgument q11EdgeS003G000082F04LogK q11EdgeS003G000082F04LogDown q11EdgeS003G000082F04LogUp q11EdgeS003G000082F04LogY q11EdgeS003G000082F04LogH0 q11EdgeS003G000082F04LogP6 q11EdgeS003G000082F04LogPositive
    q11EdgeS003G000082F04LogDown_exact q11EdgeS003G000082F04LogUp_exact q11EdgeS003G000082F04LogY_exact q11EdgeS003G000082F04LogH0_exact q11EdgeS003G000082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04LogDown = N3.frac (203763269157) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G000082F04LogUp = N3.frac (815053076629) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082F04LogY = N3.frac (-71114637787) (478641176101) := rfl
  have hBridge7 : q11EdgeS003G000082F04LogH0 = N3.frac (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508) (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465) := rfl
  have hBridge8 : q11EdgeS003G000082F04LogP6 = N3.frac (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281) (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (203763269157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 203763269156 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G000082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (478641176101 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 478641176100 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-71114637787 : Int) * 1 < (0 : Int) * 478641176101 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71114637786 rfl
  have hBridge16 : q11EdgeS003G000082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G000082F04LogY) = N3.frac (71114637787) (478641176101) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-71114637787) (478641176101))
  have hInt18 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-71114637787 : Int) * (2203080977612719830584185779690818809551494732871033714112996122342021547949479409758519868298413412403865403568915338508 : Int) * (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) = (-156671305738358426715906376333028760490701083852561885163411029229688400511776280800191693571284613849883541133503991390464913001796 : Int) * 478641176101 * 2186773531735560951591340858593590543057189621261017161667089037969195252335938597747058226052459529008472855569471118465 := rfl
  have hBridge22 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0) = N3.frac (-156671305738358426715906376333028760490701083852561885163411029229688400511776280800191693571284613849883541133503991390464913001796) (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-156671305738358426715906376333028760490701083852561885163411029229688400511776280800191693571284613849883541133503991390464913001796 : Int) * (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) = (-313342611476716853431812752666057520981402167705123770326822058459376801023552561600383387142569227699767082267007982780929826003592 : Int) * 1 * 1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) = N3.frac (-313342611476716853431812752666057520981402167705123770326822058459376801023552561600383387142569227699767082267007982780929826003592) (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (69203927200221368937415039977032763618719685756203712798727931964853943940616588503023368951147656795292703713658413000943399987651838379296005475669301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (71114637787 : Int) * (16730465638110189659940985152430915454228186409627194373844566526501048005028559616930860428798683436887982116103439561279048099281 : Int) * (69203927200221368937415039977032763618719685756203712798727931964853943940616588503023368951147656795292703713658413000943399987651838379296005475669301 : Int) = (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * 478641176101 * 144584149161497066587735101694785068695273291360083718270321725140403402530157256774493396315998989120352666467004488739965712070110953973201 := rfl
  have hBridge32 : ((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) = N3.frac (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147) (69203927200221368937415039977032763618719685756203712798727931964853943940616588503023368951147656795292703713658413000943399987651838379296005475669301) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (478641176101 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-71114637787 : Int) * (-71114637787 : Int) * (229097375459348493562201 : Int) = (5057291707576208257369 : Int) * 478641176101 * 478641176101 := rfl
  have hBridge37 : (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) = N3.frac (5057291707576208257369) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G000082F04LogY ^ 2) = (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogY) := pow_two q11EdgeS003G000082F04LogY
  have hBridge39 : (q11EdgeS003G000082F04LogY ^ 2) = N3.frac (5057291707576208257369) (229097375459348493562201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 229097375459348493562201 - (5057291707576208257369 : Int) * 1) * (229097375459348493562201 : Int) = (224040083751772285304832 : Int) * 1 * 229097375459348493562201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2)) = N3.frac (224040083751772285304832) (229097375459348493562201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (69203927200221368937415039977032763618719685756203712798727931964853943940616588503023368951147656795292703713658413000943399987651838379296005475669301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (229097375459348493562201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (67676260432063699285511584286540073231346048473653844687509500960639784908592877506452734647723054888180771424748907168933225157900353108354004556972032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (224040083751772285304832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * 229097375459348493562201 * (67676260432063699285511584286540073231346048473653844687509500960639784908592877506452734647723054888180771424748907168933225157900353108354004556972032 : Int) = (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * 69203927200221368937415039977032763618719685756203712798727931964853943940616588503023368951147656795292703713658413000943399987651838379296005475669301 * (224040083751772285304832 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))) = N3.frac (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147) (67676260432063699285511584286540073231346048473653844687509500960639784908592877506452734647723054888180771424748907168933225157900353108354004556972032) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (67676260432063699285511584286540073231346048473653844687509500960639784908592877506452734647723054888180771424748907168933225157900353108354004556972032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * (33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 : Int) = (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * 1 * 67676260432063699285511584286540073231346048473653844687509500960639784908592877506452734647723054888180771424748907168933225157900353108354004556972032 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2)))) = N3.frac (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147) (33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS003G000082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS003G000082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G000082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G000082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((815053076629 : Int) * 274877906944 - (203763269157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G000082F04LogUp - q11EdgeS003G000082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (815053076628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (203763269157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (815053076628 : Int) = (1 : Int) * 1099511627776 * (203763269157 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G000082F04LogUp - q11EdgeS003G000082F04LogDown) / q11EdgeS003G000082F04LogDown) = N3.frac (1) (815053076628) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-313342611476716853431812752666057520981402167705123770326822058459376801023552561600383387142569227699767082267007982780929826003592 : Int) * 33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 - (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * 1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965) * (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) = (-1671459641106854044770517140491435848634512964223396992859649011984358802985605167749226033404610048198843432893274646330992063875662680427427008091804887 : Int) * 1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 * 33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) = N3.frac (-1671459641106854044770517140491435848634512964223396992859649011984358802985605167749226033404610048198843432893274646330992063875662680427427008091804887) (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G000082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1671459641106854044770517140491435848634512964223396992859649011984358802985605167749226033404610048198843432893274646330992063875662680427427008091804887 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640) * (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 : Int) = (2055053412247589866882197375857632065412467770248892364635153802952931891384215328025865722091839737339200241390124934920680855806629051245121004174361839943196656142553 : Int) * 5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogK : Rat) * L2.lo)) = N3.frac (2055053412247589866882197375857632065412467770248892364635153802952931891384215328025865722091839737339200241390124934920680855806629051245121004174361839943196656142553) (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-313342611476716853431812752666057520981402167705123770326822058459376801023552561600383387142569227699767082267007982780929826003592 : Int) * 33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 + (1189781003862055960860575862911069535068258054166553937601000615170146765353504971748373612016269876156765122680029884225205696012519130131147 : Int) * 1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965) * (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) = (-1671459640714226313496038673407445813873860017650871834984686212576028599979456735182569392727646756233474373761542155846582202081344800743295695148526377 : Int) * 1046679855096446341594650116084811310309324520424144008963880350958660260186579117975372698230675947488319973983705564252639497804965 * 33838130216031849642755792143270036615673024236826922343754750480319892454296438753226367323861527444090385712374453584466612578950176554177002278486016 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) = N3.frac (-1671459640714226313496038673407445813873860017650871834984686212576028599979456735182569392727646756233474373761542155846582202081344800743295695148526377) (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (815053076628 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1671459640714226313496038673407445813873860017650871834984686212576028599979456735182569392727646756233474373761542155846582202081344800743295695148526377 : Int) * 815053076628 + (1 : Int) * 5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640) * (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) = (-1671459640707376095214863426225780493131540980484990758475623229616342204623076623844700885040300849228046518129639454695734832579846418534152550826355497 : Int) * 5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 * 815053076628 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogUp - q11EdgeS003G000082F04LogDown) / q11EdgeS003G000082F04LogDown)) = N3.frac (-1671459640707376095214863426225780493131540980484990758475623229616342204623076623844700885040300849228046518129639454695734832579846418534152550826355497) (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G000082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1671459640707376095214863426225780493131540980484990758475623229616342204623076623844700885040300849228046518129639454695734832579846418534152550826355497 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640) * (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 : Int) = (2055053412285687052931578008561368073737024141743208806231522790643139873588923975456289634320811473611677488477055982723120231984518586285203592724796912345066928994087 : Int) * 5583291485645255191054705703639556041586048999076442186719533829252782254958912394282350608437152028274913642541784841436991075526779131439205375950192640 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogUp - q11EdgeS003G000082F04LogDown) / q11EdgeS003G000082F04LogDown)) + ((q11EdgeS003G000082F04LogK : Rat) * L2.hi)) = N3.frac (2055053412285687052931578008561368073737024141743208806231522790643139873588923975456289634320811473611677488477055982723120231984518586285203592724796912345066928994087) (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4243581547170 : Int) * 532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 ≤ (2055053412247589866882197375857632065412467770248892364635153802952931891384215328025865722091839737339200241390124934920680855806629051245121004174361839943196656142553 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351230143903604515420345126861076568837981090972226333597825420927505661952342494871629093197705469163015921475290836388306811330478181396720575082530772178598130352128 rfl
  have hInt115 : (2055053412247589866882197375857632065412467770248892364635153802952931891384215328025865722091839737339200241390124934920680855806629051245121004174361839943196656142553 : Int) * 1099511627776 < ((4243581547170 : Int)+1) * 532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 181234025183352957481447943325496082222700156650877970402984613753126190670539622808191025557363503260052472474388046347612289958010123832390655381469227821401869647871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogK : Rat) * L2.lo))) = N3.frac (4243581547170) 1099511627776 := root129_rdn_cert (4243581547170 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4243581547250 : Int)-1) * 532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 < (2055053412285687052931578008561368073737024141743208806231522790643139873588923975456289634320811473611677488477055982723120231984518586285203592724796912345066928994087 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174859832873582336872251051639499669832198760810687943919717611045235492793330638756705887195697260215523344984045265160017821776898410861460098007328501954007648960511 rfl
  have hInt119 : (2055053412285687052931578008561368073737024141743208806231522790643139873588923975456289634320811473611677488477055982723120231984518586285203592724796912345066928994087 : Int) * 1099511627776 ≤ (4243581547250 : Int) * 532464169086957472901793070186572651060681247623104304000810034680631852622882117679820118755068972423068393949678882735919101288488305229111230464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 357604336213375136029542018547072981228482486812416360081092423635396359829551478923114231559371712207545048965633617575901279511589894367651132456671498045992351039488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogUp - q11EdgeS003G000082F04LogDown) / q11EdgeS003G000082F04LogDown)) + ((q11EdgeS003G000082F04LogK : Rat) * L2.hi))) = N3.frac (4243581547250) 1099511627776 := root129_rup_cert (4243581547250 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G000082F04LogPositive.lo = N3.frac (2121790773585) (549755813888) := rfl
  have hBridge122 : q11EdgeS003G000082F04LogPositive.hi = N3.frac (2121790773625) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4243581547170 : Int) * 549755813888 = (2121790773585 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogK : Rat) * L2.lo))) = q11EdgeS003G000082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4243581547250 : Int) * 549755813888 = (2121790773625 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G000082F04LogY * q11EdgeS003G000082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS003G000082F04LogY) * q11EdgeS003G000082F04LogP6) / ((1 : Rat) - (q11EdgeS003G000082F04LogY ^ 2))))) + ((q11EdgeS003G000082F04LogUp - q11EdgeS003G000082F04LogDown) / q11EdgeS003G000082F04LogDown)) + ((q11EdgeS003G000082F04LogK : Rat) * L2.hi))) = q11EdgeS003G000082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G000082F04LogValue : QI := ⟨((2121790773585 : Rat) / 549755813888), ((2121790773625 : Rat) / 549755813888)⟩
theorem q11EdgeS003G000082F04LogValue_exact : logI q11EdgeS003G000082F04LogArgument = q11EdgeS003G000082F04LogValue := by
  refine q11LogI082_exact q11EdgeS003G000082F04LogArgument q11EdgeS003G000082F04LogK q11EdgeS003G000082F04LogPositive q11EdgeS003G000082F04LogValue q11EdgeS003G000082F04LogK_exact q11EdgeS003G000082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04LogArgument = N3.frac (1206524165607179702114504425195503320469633401) (25431383460590469848806464288075360025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25431383460590469848806464288075360025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25431383460590469848806464288075360024999999 rfl
  have hInt7 : (0 : Int) * 25431383460590469848806464288075360025000000 < (1206524165607179702114504425195503320469633401 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1206524165607179702114504425195503320469633400 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G000082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F04LogPositive.lo = N3.frac (2121790773585) (549755813888) := rfl
  have hBridge10 : q11EdgeS003G000082F04LogPositive.hi = N3.frac (2121790773625) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G000082F04LogValue.lo = N3.frac (2121790773585) (549755813888) := rfl
  have hBridge12 : q11EdgeS003G000082F04LogValue.hi = N3.frac (2121790773625) (549755813888) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2121790773585 : Int) * 549755813888 = (2121790773585 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS003G000082F04LogPositive.lo = q11EdgeS003G000082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2121790773625 : Int) * 549755813888 = (2121790773625 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G000082F04LogPositive.hi = q11EdgeS003G000082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G000082F04AtanMagnitude : Rat := ((34718840625402462034549 : Rat) / 1061259268550000000000)
def q11EdgeS003G000082F04AtanReduced : Rat := ((1061259268550000000000 : Rat) / 34718840625402462034549)
def q11EdgeS003G000082F04AtanRatio : Rat := ((1061259268550000000000 : Rat) / 34718840625402462034549)
def q11EdgeS003G000082F04AtanDown : Rat := ((4201130009 : Rat) / 137438953472)
def q11EdgeS003G000082F04AtanUp : Rat := ((33609040073 : Rat) / 1099511627776)
def q11EdgeS003G000082F04AtanIndex : Nat := 0
theorem q11EdgeS003G000082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G000082F04AtanArgument = q11EdgeS003G000082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS003G000082F04AtanArgument = N3.frac (34718840625402462034549) (1061259268550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (0 : Int) * 1061259268550000000000 ≤ (34718840625402462034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34718840625402462034549 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G000082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G000082F04AtanMagnitude = N3.frac (34718840625402462034549) (1061259268550000000000) := rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34718840625402462034549 : Int) * 1061259268550000000000 = (34718840625402462034549 : Int) * 1061259268550000000000 := rfl
  have hBridge11 : q11EdgeS003G000082F04AtanArgument = q11EdgeS003G000082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G000082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS003G000082F04AtanMagnitude = q11EdgeS003G000082F04AtanReduced := by
  have hBridge1 : q11EdgeS003G000082F04AtanMagnitude = N3.frac (34718840625402462034549) (1061259268550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt5 : (1 : Int) * 1061259268550000000000 < (34718840625402462034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33657581356852462034548 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1061259268550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1061259268550000000000 * (34718840625402462034549 : Int) = (1061259268550000000000 : Int) * 1 * (34718840625402462034549 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G000082F04AtanMagnitude) = N3.frac (1061259268550000000000) (34718840625402462034549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G000082F04AtanReduced = N3.frac (1061259268550000000000) (34718840625402462034549) := rfl
  have hInt14 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1061259268550000000000 : Int) * 34718840625402462034549 = (1061259268550000000000 : Int) * 34718840625402462034549 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G000082F04AtanMagnitude) = q11EdgeS003G000082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G000082F04AtanIndex_exact : atIdx q11EdgeS003G000082F04AtanReduced = q11EdgeS003G000082F04AtanIndex := by
  have hBridge1 : q11EdgeS003G000082F04AtanReduced = N3.frac (1061259268550000000000) (34718840625402462034549) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (34718840625402462034549 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34718840625402462034548 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1061259268550000000000 : Int) * 8 < (1 : Int) * 34718840625402462034549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26228766477002462034548 rfl
  have hBridge13 : q11EdgeS003G000082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G000082F04AtanIndex]
theorem q11EdgeS003G000082F04AtanRatio_exact : (q11EdgeS003G000082F04AtanReduced - (q11EdgeS003G000082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS003G000082F04AtanReduced * ((q11EdgeS003G000082F04AtanIndex : Rat) / 4)) = q11EdgeS003G000082F04AtanRatio := by
  have hBridge1 : q11EdgeS003G000082F04AtanReduced = N3.frac (1061259268550000000000) (34718840625402462034549) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G000082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G000082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G000082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1061259268550000000000 : Int) * 1 - (0 : Int) * 34718840625402462034549) * (34718840625402462034549 : Int) = (1061259268550000000000 : Int) * 34718840625402462034549 * 1 := rfl
  have hBridge16 : (q11EdgeS003G000082F04AtanReduced - ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (1061259268550000000000) (34718840625402462034549) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1061259268550000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 34718840625402462034549 * 1 := rfl
  have hBridge22 : (q11EdgeS003G000082F04AtanReduced * ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G000082F04AtanReduced * ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1061259268550000000000 : Int) * 1 * (34718840625402462034549 : Int) = (1061259268550000000000 : Int) * 34718840625402462034549 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F04AtanReduced - ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F04AtanReduced * ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1061259268550000000000) (34718840625402462034549) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G000082F04AtanRatio = N3.frac (1061259268550000000000) (34718840625402462034549) := rfl
  have hInt35 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (34718840625402462034549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1061259268550000000000 : Int) * 34718840625402462034549 = (1061259268550000000000 : Int) * 34718840625402462034549 := rfl
  have hBridge38 : ((q11EdgeS003G000082F04AtanReduced - ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G000082F04AtanReduced * ((q11EdgeS003G000082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G000082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G000082F04AtanDown_exact : rdn q11EdgeS003G000082F04AtanRatio = q11EdgeS003G000082F04AtanDown := by
  have hBridge1 : q11EdgeS003G000082F04AtanRatio = N3.frac (1061259268550000000000) (34718840625402462034549) := rfl
  have hInt2 : 0 < (34718840625402462034549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (33609040072 : Int) * 34718840625402462034549 ≤ (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23244735598184010552472 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 < ((33609040072 : Int)+1) * 34718840625402462034549 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11474105027218451482076 rfl
  have hBridge5 : (rdn q11EdgeS003G000082F04AtanRatio) = N3.frac (33609040072) 1099511627776 := root129_rdn_cert (33609040072 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33609040072 : Int) * 137438953472 = (4201130009 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G000082F04AtanRatio) = q11EdgeS003G000082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G000082F04AtanUp_exact : rup q11EdgeS003G000082F04AtanRatio = q11EdgeS003G000082F04AtanUp := by
  have hBridge1 : q11EdgeS003G000082F04AtanRatio = N3.frac (1061259268550000000000) (34718840625402462034549) := rfl
  have hInt2 : 0 < (34718840625402462034549 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((33609040073 : Int)-1) * 34718840625402462034549 < (1061259268550000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23244735598184010552471 rfl
  have hInt4 : (1061259268550000000000 : Int) * 1099511627776 ≤ (33609040073 : Int) * 34718840625402462034549 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11474105027218451482077 rfl
  have hBridge5 : (rup q11EdgeS003G000082F04AtanRatio) = N3.frac (33609040073) 1099511627776 := root129_rup_cert (33609040073 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G000082F04AtanUp = N3.frac (33609040073) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33609040073 : Int) * 1099511627776 = (33609040073 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G000082F04AtanRatio) = q11EdgeS003G000082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G000082F04AtanH0 : Rat := ((8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS003G000082F04AtanH1 : Rat := ((146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS003G000082F04AtanH2 : Rat := ((4667695736667231756877261116310351831693146344796220488319204316462677 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS003G000082F04AtanH3 : Rat := ((35298729027502237517966908813624530756467024479 : Rat) / (693 * 2 ^ 148))
def q11EdgeS003G000082F04AtanH4 : Rat := ((207625279806091706341895 : Rat) / (99 * 2 ^ 74))
def q11EdgeS003G000082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G000082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G000082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G000082F04AtanP1 : Rat := ((17649493352520340081 : Rat) / (1 * 2 ^ 74))
def q11EdgeS003G000082F04AtanP2 : Rat := ((311504615600659673505048036823895086561 : Rat) / (1 * 2 ^ 148))
def q11EdgeS003G000082F04AtanP3 : Rat := ((5497898642323246731255356982529037774393670594548652751441 : Rat) / (1 * 2 ^ 222))
def q11EdgeS003G000082F04AtanP4 : Rat := ((97035125540514746043223421909857430030091040089744396460169202051357682806721 : Rat) / (1 * 2 ^ 296))
def q11EdgeS003G000082F04AtanP5 : Rat := ((1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401 : Rat) / (1 * 2 ^ 370))
def q11EdgeS003G000082F04AtanP6 : Rat := ((30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS003G000082F04AtanH6_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 6 0 = q11EdgeS003G000082F04AtanH6 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G000082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G000082F04AtanH5_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 5 1 = q11EdgeS003G000082F04AtanH5 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17649493352520340081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH6)) = q11EdgeS003G000082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F04AtanDown ^ 2) 5 0 q11EdgeS003G000082F04AtanH6 q11EdgeS003G000082F04AtanH5 q11EdgeS003G000082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_237116528ca4573f : q11EdgeS003G000082F04AtanH4 = N3.frac (207625279806091706341895) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanH4_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 4 2 = q11EdgeS003G000082F04AtanH4 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH4 = N3.frac (207625279806091706341895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_237116528ca4573f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17649493352520340081 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-17649493352520340081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH5) = N3.frac (-17649493352520340081) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-17649493352520340081 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207625279806091706341895 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH5)) = N3.frac (207625279806091706341895) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207625279806091706341895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207625279806091706341895 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH5)) = q11EdgeS003G000082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F04AtanDown ^ 2) 4 1 q11EdgeS003G000082F04AtanH5 q11EdgeS003G000082F04AtanH4 q11EdgeS003G000082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b140735ffc2e4ae2 : q11EdgeS003G000082F04AtanH3 = N3.frac (35298729027502237517966908813624530756467024479) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanH3_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 3 3 = q11EdgeS003G000082F04AtanH3 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH3 = N3.frac (35298729027502237517966908813624530756467024479) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b140735ffc2e4ae2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F04AtanH4 = N3.frac (207625279806091706341895) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_237116528ca4573f
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17649493352520340081 : Int) * (207625279806091706341895 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-3664480995752791175095561464353409857993495 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH4) = N3.frac (-3664480995752791175095561464353409857993495) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-3664480995752791175095561464353409857993495 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35298729027502237517966908813624530756467024479 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH4)) = N3.frac (35298729027502237517966908813624530756467024479) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35298729027502237517966908813624530756467024479 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35298729027502237517966908813624530756467024479 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH4)) = q11EdgeS003G000082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F04AtanDown ^ 2) 3 2 q11EdgeS003G000082F04AtanH4 q11EdgeS003G000082F04AtanH3 q11EdgeS003G000082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_1dd3547498dd4152 : q11EdgeS003G000082F04AtanH2 = N3.frac (4667695736667231756877261116310351831693146344796220488319204316462677) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanH2_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 2 4 = q11EdgeS003G000082F04AtanH2 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH2 = N3.frac (4667695736667231756877261116310351831693146344796220488319204316462677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1dd3547498dd4152
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F04AtanH3 = N3.frac (35298729027502237517966908813624530756467024479) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_b140735ffc2e4ae2
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17649493352520340081 : Int) * (35298729027502237517966908813624530756467024479 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-623004683323317509759849503159836502897785281786738806399231842799 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH3) = N3.frac (-623004683323317509759849503159836502897785281786738806399231842799) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-623004683323317509759849503159836502897785281786738806399231842799 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4667695736667231756877261116310351831693146344796220488319204316462677 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH3)) = N3.frac (4667695736667231756877261116310351831693146344796220488319204316462677) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4667695736667231756877261116310351831693146344796220488319204316462677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4667695736667231756877261116310351831693146344796220488319204316462677 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH3)) = q11EdgeS003G000082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F04AtanDown ^ 2) 2 3 q11EdgeS003G000082F04AtanH3 q11EdgeS003G000082F04AtanH2 q11EdgeS003G000082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_dc2e4f0d6bcf6eea : q11EdgeS003G000082F04AtanH1 = N3.frac (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanH1_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 1 5 = q11EdgeS003G000082F04AtanH1 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH1 = N3.frac (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dc2e4f0d6bcf6eea
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F04AtanH2 = N3.frac (4667695736667231756877261116310351831693146344796220488319204316462677) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_1dd3547498dd4152
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17649493352520340081 : Int) * (4667695736667231756877261116310351831693146344796220488319204316462677 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-82382464875895838706949282394706939778568288209685703439512109534723596195507042983656837 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH2) = N3.frac (-82382464875895838706949282394706939778568288209685703439512109534723596195507042983656837) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-82382464875895838706949282394706939778568288209685703439512109534723596195507042983656837 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH2)) = N3.frac (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH2)) = q11EdgeS003G000082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F04AtanDown ^ 2) 1 4 q11EdgeS003G000082F04AtanH2 q11EdgeS003G000082F04AtanH1 q11EdgeS003G000082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1fac706e56541105 : q11EdgeS003G000082F04AtanH0 = N3.frac (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanH0_exact : hsum (-q11EdgeS003G000082F04AtanDown ^ 2) 0 6 = q11EdgeS003G000082F04AtanH0 := by
  have hBridge1 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge8 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (-17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G000082F04AtanH0 = N3.frac (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1fac706e56541105
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G000082F04AtanH1 = N3.frac (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_dc2e4f0d6bcf6eea
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17649493352520340081 : Int) * (146966152076769818513796473849657279061124306379550087389356876578234676480470361434630341243 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-2593878124124442284969382111074392151088167297500385481662077137938772466134558036370402133132814744503440260683 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH1) = N3.frac (-2593878124124442284969382111074392151088167297500385481662077137938772466134558036370402133132814744503440260683) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-2593878124124442284969382111074392151088167297500385481662077137938772466134558036370402133132814744503440260683 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH1)) = N3.frac (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G000082F04AtanDown ^ 2)) * q11EdgeS003G000082F04AtanH1)) = q11EdgeS003G000082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G000082F04AtanDown ^ 2) 0 5 q11EdgeS003G000082F04AtanH1 q11EdgeS003G000082F04AtanH0 q11EdgeS003G000082F04AtanH1_exact hBridge33
theorem q11EdgeS003G000082F04AtanP0_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G000082F04AtanP0 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G000082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_26e771ccecfbf0ed : q11EdgeS003G000082F04AtanP1 = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanP1_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G000082F04AtanP1 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP1 = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_26e771ccecfbf0ed
  have hBridge2 : q11EdgeS003G000082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge10 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17649493352520340081 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04AtanP0 * (q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17649493352520340081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (17649493352520340081 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F04AtanP0 * (q11EdgeS003G000082F04AtanDown ^ 2)) = q11EdgeS003G000082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04AtanDown ^ 2) 0 q11EdgeS003G000082F04AtanP0 q11EdgeS003G000082F04AtanP1 q11EdgeS003G000082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_78cbd0ca2124fd29 : q11EdgeS003G000082F04AtanP2 = N3.frac (311504615600659673505048036823895086561) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanP2_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G000082F04AtanP2 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP2 = N3.frac (311504615600659673505048036823895086561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78cbd0ca2124fd29
  have hBridge2 : q11EdgeS003G000082F04AtanP1 = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_26e771ccecfbf0ed
  have hBridge3 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge10 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17649493352520340081 : Int) * (17649493352520340081 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (311504615600659673505048036823895086561 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04AtanP1 * (q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (311504615600659673505048036823895086561) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (311504615600659673505048036823895086561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (311504615600659673505048036823895086561 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F04AtanP1 * (q11EdgeS003G000082F04AtanDown ^ 2)) = q11EdgeS003G000082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04AtanDown ^ 2) 1 q11EdgeS003G000082F04AtanP1 q11EdgeS003G000082F04AtanP2 q11EdgeS003G000082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38f1e7248695ffc3 : q11EdgeS003G000082F04AtanP3 = N3.frac (5497898642323246731255356982529037774393670594548652751441) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanP3_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G000082F04AtanP3 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP3 = N3.frac (5497898642323246731255356982529037774393670594548652751441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_38f1e7248695ffc3
  have hBridge2 : q11EdgeS003G000082F04AtanP2 = N3.frac (311504615600659673505048036823895086561) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_78cbd0ca2124fd29
  have hBridge3 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge10 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (311504615600659673505048036823895086561 : Int) * (17649493352520340081 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5497898642323246731255356982529037774393670594548652751441 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04AtanP2 * (q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (5497898642323246731255356982529037774393670594548652751441) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5497898642323246731255356982529037774393670594548652751441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5497898642323246731255356982529037774393670594548652751441 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F04AtanP2 * (q11EdgeS003G000082F04AtanDown ^ 2)) = q11EdgeS003G000082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04AtanDown ^ 2) 2 q11EdgeS003G000082F04AtanP2 q11EdgeS003G000082F04AtanP3 q11EdgeS003G000082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cc5c56200e0358de : q11EdgeS003G000082F04AtanP4 = N3.frac (97035125540514746043223421909857430030091040089744396460169202051357682806721) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanP4_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G000082F04AtanP4 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP4 = N3.frac (97035125540514746043223421909857430030091040089744396460169202051357682806721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cc5c56200e0358de
  have hBridge2 : q11EdgeS003G000082F04AtanP3 = N3.frac (5497898642323246731255356982529037774393670594548652751441) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_38f1e7248695ffc3
  have hBridge3 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge10 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5497898642323246731255356982529037774393670594548652751441 : Int) * (17649493352520340081 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (97035125540514746043223421909857430030091040089744396460169202051357682806721 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04AtanP3 * (q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (97035125540514746043223421909857430030091040089744396460169202051357682806721) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97035125540514746043223421909857430030091040089744396460169202051357682806721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (97035125540514746043223421909857430030091040089744396460169202051357682806721 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F04AtanP3 * (q11EdgeS003G000082F04AtanDown ^ 2)) = q11EdgeS003G000082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04AtanDown ^ 2) 3 q11EdgeS003G000082F04AtanP3 q11EdgeS003G000082F04AtanP4 q11EdgeS003G000082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_719a2dacd52e2249 : q11EdgeS003G000082F04AtanP5 = N3.frac (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanP5_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G000082F04AtanP5 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP5 = N3.frac (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_719a2dacd52e2249
  have hBridge2 : q11EdgeS003G000082F04AtanP4 = N3.frac (97035125540514746043223421909857430030091040089744396460169202051357682806721) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_cc5c56200e0358de
  have hBridge3 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge10 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97035125540514746043223421909857430030091040089744396460169202051357682806721 : Int) * (17649493352520340081 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04AtanP4 * (q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F04AtanP4 * (q11EdgeS003G000082F04AtanDown ^ 2)) = q11EdgeS003G000082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04AtanDown ^ 2) 4 q11EdgeS003G000082F04AtanP4 q11EdgeS003G000082F04AtanP5 q11EdgeS003G000082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f6862d88a7e92aef : q11EdgeS003G000082F04AtanP6 = N3.frac (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanP6_exact : (q11EdgeS003G000082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G000082F04AtanP6 := by
  have hBridge1 : q11EdgeS003G000082F04AtanP6 = N3.frac (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f6862d88a7e92aef
  have hBridge2 : q11EdgeS003G000082F04AtanP5 = N3.frac (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_719a2dacd52e2249
  have hBridge3 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4201130009 : Int) * (4201130009 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (17649493352520340081 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G000082F04AtanDown ^ 2) = (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanDown) := pow_two q11EdgeS003G000082F04AtanDown
  have hBridge10 : (q11EdgeS003G000082F04AtanDown ^ 2) = N3.frac (17649493352520340081) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1712620803188291682031436701386545159441569361859018612940680510923962741140455813250413512484401 : Int) * (17649493352520340081 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G000082F04AtanP5 * (q11EdgeS003G000082F04AtanDown ^ 2)) = N3.frac (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G000082F04AtanP5 * (q11EdgeS003G000082F04AtanDown ^ 2)) = q11EdgeS003G000082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G000082F04AtanDown ^ 2) 5 q11EdgeS003G000082F04AtanP5 q11EdgeS003G000082F04AtanP6 q11EdgeS003G000082F04AtanP5_exact hBridge19
def q11EdgeS003G000082F04AtanSeries : QI := ⟨((8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Rat) / (45045 * 2 ^ 481)), ((8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G000082F04AtanShifted : QI := ⟨((8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Rat) / (45045 * 2 ^ 481)), ((8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS003G000082F04AtanPositive : QI := ⟨((8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139 : Rat) / (859165191650390625 * 2 ^ 481)), ((8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS003G000082F04AtanValue : QI := ⟨((211688780981 : Rat) / 137438953472), ((846755123925 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_5111518dcd53f88c : q11EdgeS003G000082F04AtanSeries.lo = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97258778846c4133 : q11EdgeS003G000082F04AtanSeries.hi = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanSeries_exact : atser q11EdgeS003G000082F04AtanRatio = q11EdgeS003G000082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G000082F04AtanRatio q11EdgeS003G000082F04AtanDown q11EdgeS003G000082F04AtanUp q11EdgeS003G000082F04AtanH0 q11EdgeS003G000082F04AtanP6 q11EdgeS003G000082F04AtanSeries
    q11EdgeS003G000082F04AtanDown_exact q11EdgeS003G000082F04AtanUp_exact q11EdgeS003G000082F04AtanH0_exact q11EdgeS003G000082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04AtanDown = N3.frac (4201130009) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G000082F04AtanUp = N3.frac (33609040073) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G000082F04AtanH0 = N3.frac (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_1fac706e56541105
  have hBridge7 : q11EdgeS003G000082F04AtanP6 = N3.frac (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f6862d88a7e92aef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (4201130009 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4201130009 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G000082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (4201130009 : Int) * (8330410972370679663583370092192979674902213625437043846967119456413784002084514536723787835975768106605286964183477 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (34997139523329332206406120567665023531358753802352250645742369184627715492401372574427037621866969189484582183287713406661293 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanH0) = N3.frac (34997139523329332206406120567665023531358753802352250645742369184627715492401372574427037621866969189484582183287713406661293) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4201130009 : Int) * (30226889481259799693704020668210501991557606205151615486857641903546505122503467931778933610088045493571779727576481 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) = N3.frac (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) / (13 : Rat)) = N3.frac (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((34997139523329332206406120567665023531358753802352250645742369184627715492401372574427037621866969189484582183287713406661293 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanH0) - ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) / (13 : Rat))) = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((34997139523329332206406120567665023531358753802352250645742369184627715492401372574427037621866969189484582183287713406661293 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (126987092478446987618548969593175372245686924080667062216666784511965106197221540334765642743359593055201620409059399171718329 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8594004571426715498041481650323510405630152924330319671980286973801527407027864055934781758484314416020389302818824168568209469196547113775590794241 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanH0) + ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) / (13 : Rat))) = N3.frac (8594004571426715498041481650323510405630152924330319671980286973801527407027864055934781758484314416020389302818824168568209469196547113775590794241) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((33609040073 : Int) * 137438953472 - (4201130009 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS003G000082F04AtanUp - q11EdgeS003G000082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8594004571426715498041481650323510405630152924330319671980286973801527407027864055934781758484314416020389302818824168568209469196547113775590794241 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanH0) + ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F04AtanUp - q11EdgeS003G000082F04AtanDown)) = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G000082F04AtanSeries.lo = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5111518dcd53f88c
  have hBridge52 : q11EdgeS003G000082F04AtanSeries.hi = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_97258778846c4133
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanH0) - ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) / (13 : Rat))) = q11EdgeS003G000082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanH0) + ((q11EdgeS003G000082F04AtanDown * q11EdgeS003G000082F04AtanP6) / (13 : Rat))) + (q11EdgeS003G000082F04AtanUp - q11EdgeS003G000082F04AtanDown)) = q11EdgeS003G000082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f50fac4920dfbd34 : q11EdgeS003G000082F04AtanShifted.lo = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11b550a022c8725c : q11EdgeS003G000082F04AtanShifted.hi = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanShifted_exact : atanS q11EdgeS003G000082F04AtanReduced = q11EdgeS003G000082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G000082F04AtanReduced q11EdgeS003G000082F04AtanRatio q11EdgeS003G000082F04AtanIndex q11EdgeS003G000082F04AtanSeries q11EdgeS003G000082F04AtanShifted
    q11EdgeS003G000082F04AtanIndex_exact q11EdgeS003G000082F04AtanRatio_exact q11EdgeS003G000082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04AtanSeries.lo = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5111518dcd53f88c
  have hBridge5 : q11EdgeS003G000082F04AtanSeries.hi = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_97258778846c4133
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G000082F04AtanSeries.lo) = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G000082F04AtanSeries.hi) = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G000082F04AtanShifted.lo = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f50fac4920dfbd34
  have hBridge17 : q11EdgeS003G000082F04AtanShifted.hi = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11b550a022c8725c
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G000082F04AtanSeries.lo) = q11EdgeS003G000082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G000082F04AtanSeries.hi) = q11EdgeS003G000082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G000082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_91f2b7c8a5c64d37 : q11EdgeS003G000082F04AtanPositive.lo = N3.frac (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6381b3ec06507d88 : q11EdgeS003G000082F04AtanPositive.hi = N3.frac (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS003G000082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G000082F04AtanPositive_exact : atanP q11EdgeS003G000082F04AtanMagnitude = q11EdgeS003G000082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G000082F04AtanMagnitude q11EdgeS003G000082F04AtanReduced q11EdgeS003G000082F04AtanShifted q11EdgeS003G000082F04AtanPositive
    q11EdgeS003G000082F04AtanReduced_exact q11EdgeS003G000082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04AtanMagnitude = N3.frac (34718840625402462034549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (1 : Int) * 1061259268550000000000 < (34718840625402462034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33657581356852462034548 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G000082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G000082F04AtanShifted.lo = N3.frac (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f50fac4920dfbd34
  have hBridge24 : q11EdgeS003G000082F04AtanShifted.hi = N3.frac (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_11b550a022c8725c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8594004571682500266290666122079715803491990145033130414887788864624806516575456999161875582361097821328213363839797198144414625329485130419035694081 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F04AtanShifted.hi) = N3.frac (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (8594004571426715497161461099447872781433608565049614342317676589922504665866363239266863572537569141500463398607342188695662239761765477515582774271 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F04AtanShifted.lo) = N3.frac (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G000082F04AtanPositive.lo = N3.frac (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91f2b7c8a5c64d37
  have hBridge46 : q11EdgeS003G000082F04AtanPositive.hi = N3.frac (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6381b3ec06507d88
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G000082F04AtanShifted.hi) = q11EdgeS003G000082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G000082F04AtanShifted.lo) = q11EdgeS003G000082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G000082F04AtanValue_exact : atanI q11EdgeS003G000082F04AtanArgument = q11EdgeS003G000082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G000082F04AtanArgument q11EdgeS003G000082F04AtanMagnitude q11EdgeS003G000082F04AtanPositive q11EdgeS003G000082F04AtanValue
    q11EdgeS003G000082F04AtanMagnitude_exact q11EdgeS003G000082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04AtanArgument = N3.frac (34718840625402462034549) (1061259268550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1061259268550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1061259268549999999999 rfl
  have hInt7 : (0 : Int) * 1061259268550000000000 ≤ (34718840625402462034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34718840625402462034549 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G000082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G000082F04AtanPositive.lo = N3.frac (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_91f2b7c8a5c64d37
  have hBridge10 : q11EdgeS003G000082F04AtanPositive.hi = N3.frac (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_6381b3ec06507d88
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1693510247848 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3522423689690268037757831467940348226703092241218973584410350405494305835270815443933159587045645509153678797390099222411104857278238685894638137393967892858404864 rfl
  have hInt13 : (8262140775176765404471250277086839724874630323398746830204513906882121263438774015481957687431493041379080457113657443212343543546469876819679569373249618854419139 : Int) * 1099511627776 < ((1693510247848 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1841771693342869095366865157427128284010317309880560469027863905965230525475047225375281133035492943028877511827878733533927417520098899997918662606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS003G000082F04AtanPositive.lo) = N3.frac (1693510247848) 1099511627776 := root129_rdn_cert (1693510247848 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1693510247850 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3522423737635612607393625523479488166965430438664728694938924090672515377216464410688760111489142269606927919699159032752405317459760341077774043411404597911093247 rfl
  have hInt17 : (8262140775181644111794999755562823949626755530386964142731113186439649532359931871705221632239974107194261080155905310183506271411524145965391610473841953756538173 : Int) * 1099511627776 ≤ (1693510247850 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1841771645397524525731071101887988343747979112434805358499290220787020983529398258619680608591996182575628389518818923192626957338577244814782756588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS003G000082F04AtanPositive.hi) = N3.frac (1693510247850) 1099511627776 := root129_rup_cert (1693510247850 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G000082F04AtanValue.lo = N3.frac (211688780981) (137438953472) := rfl
  have hBridge20 : q11EdgeS003G000082F04AtanValue.hi = N3.frac (846755123925) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1693510247848 : Int) * 137438953472 = (211688780981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G000082F04AtanPositive.lo) = q11EdgeS003G000082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1693510247850 : Int) * 549755813888 = (846755123925 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G000082F04AtanPositive.hi) = q11EdgeS003G000082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G000082F04 : EV := ⟨⟨((3697198244059 : Rat) / 549755813888), ((7394396488395 : Rat) / 1099511627776)⟩, ⟨((2121790773585 : Rat) / 1099511627776), ((2121790773625 : Rat) / 1099511627776)⟩, ⟨((211688780981 : Rat) / 137438953472), ((846755123925 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G000082F04AtU_exact : edge q11EdgeS003G000082F04U q11EdgeS003G000082Y = q11EdgeS003G000082F04 := by
  refine q11Edge082_exact q11EdgeS003G000082F04U q11EdgeS003G000082Y q11EdgeS003G000082F04LogArgument q11EdgeS003G000082F04AtanArgument q11EdgeS003G000082F04LogValue q11EdgeS003G000082F04AtanValue q11EdgeS003G000082F04
    q11EdgeS003G000082F04LogArgument_exact q11EdgeS003G000082F04AtanArgument_exact q11EdgeS003G000082F04LogValue_exact q11EdgeS003G000082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G000082F04U = N3.frac (34718840625402462034549) (5042953842797936005000) := rfl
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
  have hInt18 : (0 : Int) * 5042953842797936005000 ≤ (34718840625402462034549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34718840625402462034549 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G000082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1008590768559587201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008590768559587200 rfl
  have hInt22 : (0 : Int) * 1008590768559587201 ≤ (212251853710000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 212251853710000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G000082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G000082F04LogValue.lo = N3.frac (2121790773585) (549755813888) := rfl
  have hBridge25 : q11EdgeS003G000082F04LogValue.hi = N3.frac (2121790773625) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2121790773585 : Int) * (1099511627776 : Int) = (2121790773585 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) = N3.frac (2121790773585) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2121790773625 : Int) * (1099511627776 : Int) = (2121790773625 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) = N3.frac (2121790773625) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G000082F04AtanValue.lo = N3.frac (211688780981) (137438953472) := rfl
  have hBridge37 : q11EdgeS003G000082F04AtanValue.hi = N3.frac (846755123925) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2121790773585 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022279145809 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) - (1 : Rat)) = N3.frac (1022279145809) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (34718840625402462034549 : Int) * (1022279145809 : Int) * (5544786388493993031110628474880000 : Int) = (35492346738015236235524303966555141 : Int) * 5042953842797936005000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) - (1 : Rat))) = N3.frac (35492346738015236235524303966555141) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1082966091502733013888794624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (212251853710000000 : Int) * (211688780981 : Int) * (1082966091502733013888794624 : Int) = (351026063850214392886796875 : Int) * 1008590768559587201 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.lo) = N3.frac (351026063850214392886796875) (1082966091502733013888794624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1082966091502733013888794624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((35492346738015236235524303966555141 : Int) * 1082966091502733013888794624 + (351026063850214392886796875 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (37289600184928333927104703966555141 : Int) * 5544786388493993031110628474880000 * 1082966091502733013888794624 := rfl
  have hBridge57 : ((q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.lo)) = N3.frac (37289600184928333927104703966555141) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2121790773625 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1022279145849 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) - (1 : Rat)) = N3.frac (1022279145849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5042953842797936005000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (34718840625402462034549 : Int) * (1022279145849 : Int) * (5544786388493993031110628474880000 : Int) = (35492346739403989860540402447937101 : Int) * 5042953842797936005000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) - (1 : Rat))) = N3.frac (35492346739403989860540402447937101) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1008590768559587201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (212251853710000000 : Int) * (846755123925 : Int) * (4331864366010932055555178496 : Int) = (1404104255402515789154296875 : Int) * 1008590768559587201 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.hi) = N3.frac (1404104255402515789154296875) (4331864366010932055555178496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4331864366010932055555178496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5544786388493993031110628474880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((35492346739403989860540402447937101 : Int) * 4331864366010932055555178496 + (1404104255402515789154296875 : Int) * 5544786388493993031110628474880000) * (5544786388493993031110628474880000 : Int) = (37289600186319210070657902447937101 : Int) * 5544786388493993031110628474880000 * 4331864366010932055555178496 := rfl
  have hBridge77 : ((q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.hi)) = N3.frac (37289600186319210070657902447937101) (5544786388493993031110628474880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7394396488118 : Int) * 5544786388493993031110628474880000 ≤ (37289600184928333927104703966555141 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2312585911382473257124562695356416 rfl
  have hInt80 : (37289600184928333927104703966555141 : Int) * 1099511627776 < ((7394396488118 : Int)+1) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3232200477111519773986065779523583 rfl
  have hBridge81 : (rdn ((q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.lo))) = N3.frac (7394396488118) 1099511627776 := root129_rdn_cert (7394396488118 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5544786388493993031110628474880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7394396488395 : Int)-1) * 5544786388493993031110628474880000 < (37289600186319210070657902447937101 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1236035320023107386081173229797375 rfl
  have hInt84 : (37289600186319210070657902447937101 : Int) * 1099511627776 ≤ (7394396488395 : Int) * 5544786388493993031110628474880000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4308751068470885645029455245082624 rfl
  have hBridge85 : (rup ((q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.hi))) = N3.frac (7394396488395) 1099511627776 := root129_rup_cert (7394396488395 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G000082F04.g.lo = N3.frac (3697198244059) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7394396488118 : Int) * 549755813888 = (3697198244059 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.lo))) = q11EdgeS003G000082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G000082F04.g.hi = N3.frac (7394396488395) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7394396488395 : Int) * 1099511627776 = (7394396488395 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G000082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS003G000082Y * q11EdgeS003G000082F04AtanValue.hi))) = q11EdgeS003G000082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G000082F04.l.lo = N3.frac (2121790773585) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2121790773585 : Int) * 1099511627776 = (2121790773585 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.lo) = q11EdgeS003G000082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G000082F04.l.hi = N3.frac (2121790773625) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2121790773625 : Int) * 1099511627776 = (2121790773625 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G000082F04LogValue.hi) = q11EdgeS003G000082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G000082F04.a.lo = N3.frac (211688780981) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (211688780981 : Int) * 137438953472 = (211688780981 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS003G000082F04AtanValue.lo = q11EdgeS003G000082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G000082F04.a.hi = N3.frac (846755123925) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (846755123925 : Int) * 549755813888 = (846755123925 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G000082F04AtanValue.hi = q11EdgeS003G000082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G000082F04_exact : edge (q11EdgeS003G000082X + frequencyEdge 4) q11EdgeS003G000082Y = q11EdgeS003G000082F04 := by
  rw [q11EdgeS003G000082F04U_exact]
  exact q11EdgeS003G000082F04AtU_exact

end Li2Lean.P0.Q11Data
end
