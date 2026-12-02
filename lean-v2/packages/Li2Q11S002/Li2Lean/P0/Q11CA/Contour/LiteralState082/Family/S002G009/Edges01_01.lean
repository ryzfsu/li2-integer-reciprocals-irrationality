/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G009.Coordinates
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
def q11EdgeS002G009082P01U : Rat := ((317018335075517787743 : Rat) / 156988604197414722500)
def q11EdgeS002G009082P01LogArgument : Rat := ((101105830129000544525518034575596801034049 : Rat) / 24645421847852539427617352659752006250000)
def q11EdgeS002G009082P01AtanArgument : Rat := ((317018335075517787743 : Rat) / 24600921831250000000)
theorem q11EdgeS002G009082P01U_exact : q11EdgeS002G009082X - pinnedEdge 1 = q11EdgeS002G009082P01U := by
  have hBridge1 : q11EdgeS002G009082X = N3.frac (751778123299096617361) (313977208394829445000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313977208394829445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751778123299096617361 : Int) * 32 - (12 : Int) * 313977208394829445000) * (156988604197414722500 : Int) = (317018335075517787743 : Int) * 313977208394829445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G009082X - pinnedEdge 1) = N3.frac (317018335075517787743) (156988604197414722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G009082P01U = N3.frac (317018335075517787743) (156988604197414722500) := rfl
  have hInt9 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (317018335075517787743 : Int) * 156988604197414722500 = (317018335075517787743 : Int) * 156988604197414722500 := rfl
  have hBridge12 : (q11EdgeS002G009082X - pinnedEdge 1) = q11EdgeS002G009082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G009082P01LogArgument_exact : q11EdgeS002G009082P01U ^ 2 + q11EdgeS002G009082Y ^ 2 = q11EdgeS002G009082P01LogArgument := by
  have hBridge1 : q11EdgeS002G009082P01U = N3.frac (317018335075517787743) (156988604197414722500) := rfl
  have hInt2 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (317018335075517787743 : Int) * (317018335075517787743 : Int) * (24645421847852539427617352659752006250000 : Int) = (100500624774053271672041472075596801034049 : Int) * 156988604197414722500 * 156988604197414722500 := rfl
  have hBridge6 : (q11EdgeS002G009082P01U * q11EdgeS002G009082P01U) = N3.frac (100500624774053271672041472075596801034049) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01U ^ 2) = (q11EdgeS002G009082P01U * q11EdgeS002G009082P01U) := pow_two q11EdgeS002G009082P01U
  have hBridge8 : (q11EdgeS002G009082P01U ^ 2) = N3.frac (100500624774053271672041472075596801034049) (24645421847852539427617352659752006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt10 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9840368732500000 : Int) * (9840368732500000 : Int) * (3943267495656406308418776425560321 : Int) = (96832856791563656556250000000000 : Int) * 62795441678965889 * 62795441678965889 := rfl
  have hBridge14 : (q11EdgeS002G009082Y * q11EdgeS002G009082Y) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G009082Y ^ 2) = (q11EdgeS002G009082Y * q11EdgeS002G009082Y) := pow_two q11EdgeS002G009082Y
  have hBridge16 : (q11EdgeS002G009082Y ^ 2) = N3.frac (96832856791563656556250000000000) (3943267495656406308418776425560321) := hBridge15.trans hBridge14
  have hInt17 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3943267495656406308418776425560321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((100500624774053271672041472075596801034049 : Int) * 3943267495656406308418776425560321 + (96832856791563656556250000000000 : Int) * 24645421847852539427617352659752006250000) * (24645421847852539427617352659752006250000 : Int) = (101105830129000544525518034575596801034049 : Int) * 24645421847852539427617352659752006250000 * 3943267495656406308418776425560321 := rfl
  have hBridge21 : ((q11EdgeS002G009082P01U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = N3.frac (101105830129000544525518034575596801034049) (24645421847852539427617352659752006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G009082P01LogArgument = N3.frac (101105830129000544525518034575596801034049) (24645421847852539427617352659752006250000) := rfl
  have hInt23 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101105830129000544525518034575596801034049 : Int) * 24645421847852539427617352659752006250000 = (101105830129000544525518034575596801034049 : Int) * 24645421847852539427617352659752006250000 := rfl
  have hBridge26 : ((q11EdgeS002G009082P01U ^ 2) + (q11EdgeS002G009082Y ^ 2)) = q11EdgeS002G009082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G009082P01AtanArgument_exact : q11EdgeS002G009082P01U / q11EdgeS002G009082Y = q11EdgeS002G009082P01AtanArgument := by
  have hBridge1 : q11EdgeS002G009082P01U = N3.frac (317018335075517787743) (156988604197414722500) := rfl
  have hBridge2 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
  have hInt3 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (9840368732500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (317018335075517787743 : Int) * 62795441678965889 * (24600921831250000000 : Int) = (317018335075517787743 : Int) * 156988604197414722500 * (9840368732500000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G009082P01U / q11EdgeS002G009082Y) = N3.frac (317018335075517787743) (24600921831250000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G009082P01AtanArgument = N3.frac (317018335075517787743) (24600921831250000000) := rfl
  have hInt10 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (317018335075517787743 : Int) * 24600921831250000000 = (317018335075517787743 : Int) * 24600921831250000000 := rfl
  have hBridge13 : (q11EdgeS002G009082P01U / q11EdgeS002G009082Y) = q11EdgeS002G009082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G009082P01LogK : Int := 2
def q11EdgeS002G009082P01LogDown : Rat := ((563832080807 : Rat) / 549755813888)
def q11EdgeS002G009082P01LogUp : Rat := ((1127664161615 : Rat) / 1099511627776)
def q11EdgeS002G009082P01LogY : Rat := ((14076266919 : Rat) / 1113587894695)
theorem q11EdgeS002G009082P01LogK_exact : logRed q11EdgeS002G009082P01LogArgument = q11EdgeS002G009082P01LogK := by
  have hBridge1 : q11EdgeS002G009082P01LogArgument = N3.frac (101105830129000544525518034575596801034049) (24645421847852539427617352659752006250000) := rfl
  have hInt2 : (24645421847852539427617352659752006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9984789255501875945782457595329665561551 : Int) * 101105830129000544525518034575596801034049 + (40961782377793070627374273752620752840489 : Int) * 24645421847852539427617352659752006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G009082P01LogArgument.num = (101105830129000544525518034575596801034049 : Int) ∧ q11EdgeS002G009082P01LogArgument.den = (24645421847852539427617352659752006250000 : Nat) := N3.canonical hInt2 (-9984789255501875945782457595329665561551) (40961782377793070627374273752620752840489) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 101105830129000544525518034575596801034049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (101105830129000544525518034575596801034049 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 101105830129000544525518034575596801034049 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24645421847852539427617352659752006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24645421847852539427617352659752006250000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24645421847852539427617352659752006250000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101105830129000544525518034575596801034049 : Int) * 1 * (98581687391410157710469410639008025000000 : Int) = (101105830129000544525518034575596801034049 : Int) * 24645421847852539427617352659752006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS002G009082P01LogArgument / pow2z (2 : Int)) = N3.frac (101105830129000544525518034575596801034049) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (101105830129000544525518034575596801034049 : Int) * 3 ≤ (4 : Int) * 98581687391410157710469410639008025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 91009259178638997265323538829241696897853 rfl
  have hBridge42 : (q11EdgeS002G009082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (98581687391410157710469410639008025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98581687391410157710469410639008024999999 rfl
  have hInt45 : (2 : Int) * 98581687391410157710469410639008025000000 ≤ (101105830129000544525518034575596801034049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 106154115604181318155615282448774353102147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G009082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 134 = 2 := rfl
  have he : (Nat.log2 q11EdgeS002G009082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G009082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 101105830129000544525518034575596801034049 : Int) - (Nat.log2 24645421847852539427617352659752006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G009082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS002G009082P01LogDown_exact : rdn (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK) = q11EdgeS002G009082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogArgument = N3.frac (101105830129000544525518034575596801034049) (24645421847852539427617352659752006250000) := rfl
  have hInt10 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101105830129000544525518034575596801034049 : Int) * 1 * (98581687391410157710469410639008025000000 : Int) = (101105830129000544525518034575596801034049 : Int) * 24645421847852539427617352659752006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK) = N3.frac (101105830129000544525518034575596801034049) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98581687391410157710469410639008025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1127664161614 : Int) * 98581687391410157710469410639008025000000 ≤ (101105830129000544525518034575596801034049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53162615462694067229011515362663640145024 rfl
  have hInt18 : (101105830129000544525518034575596801034049 : Int) * 1099511627776 < ((1127664161614 : Int)+1) * 98581687391410157710469410639008025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45419071928716090481457895276344384854975 rfl
  have hBridge19 : (rdn (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK)) = N3.frac (1127664161614) 1099511627776 := root129_rdn_cert (1127664161614 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P01LogDown = N3.frac (563832080807) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127664161614 : Int) * 549755813888 = (563832080807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK)) = q11EdgeS002G009082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P01LogUp_exact : rup (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK) = q11EdgeS002G009082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G009082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS002G009082P01LogK]
  have hBridge8 : pow2z q11EdgeS002G009082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogArgument = N3.frac (101105830129000544525518034575596801034049) (24645421847852539427617352659752006250000) := rfl
  have hInt10 : (24645421847852539427617352659752006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (98581687391410157710469410639008025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101105830129000544525518034575596801034049 : Int) * 1 * (98581687391410157710469410639008025000000 : Int) = (101105830129000544525518034575596801034049 : Int) * 24645421847852539427617352659752006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK) = N3.frac (101105830129000544525518034575596801034049) (98581687391410157710469410639008025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (98581687391410157710469410639008025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1127664161615 : Int)-1) * 98581687391410157710469410639008025000000 < (101105830129000544525518034575596801034049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53162615462694067229011515362663640145023 rfl
  have hInt18 : (101105830129000544525518034575596801034049 : Int) * 1099511627776 ≤ (1127664161615 : Int) * 98581687391410157710469410639008025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45419071928716090481457895276344384854976 rfl
  have hBridge19 : (rup (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK)) = N3.frac (1127664161615) 1099511627776 := root129_rup_cert (1127664161615 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G009082P01LogUp = N3.frac (1127664161615) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1127664161615 : Int) * 1099511627776 = (1127664161615 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G009082P01LogArgument / pow2z q11EdgeS002G009082P01LogK)) = q11EdgeS002G009082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G009082P01LogY_exact : logCoordinate q11EdgeS002G009082P01LogDown = q11EdgeS002G009082P01LogY := by
  have hBridge1 : q11EdgeS002G009082P01LogDown = N3.frac (563832080807) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((563832080807 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (14076266919 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G009082P01LogDown - (1 : Rat)) = N3.frac (14076266919) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((563832080807 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1113587894695 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G009082P01LogDown + (1 : Rat)) = N3.frac (1113587894695) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14076266919 : Int) * 549755813888 * (1113587894695 : Int) = (14076266919 : Int) * 549755813888 * (1113587894695 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G009082P01LogDown - (1 : Rat)) / (q11EdgeS002G009082P01LogDown + (1 : Rat))) = N3.frac (14076266919) (1113587894695) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G009082P01LogDown = ((q11EdgeS002G009082P01LogDown - (1 : Rat)) / (q11EdgeS002G009082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G009082P01LogDown = N3.frac (14076266919) (1113587894695) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt23 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14076266919 : Int) * 1113587894695 = (14076266919 : Int) * 1113587894695 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G009082P01LogDown = q11EdgeS002G009082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G009082P01LogH0 : Rat := ((20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812 : Rat) / 20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375)
def q11EdgeS002G009082P01LogH1 : Rat := ((16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751 : Rat) / 49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125)
def q11EdgeS002G009082P01LogH2 : Rat := ((2670082082600504604739061726665705572118136777447219472957323660231053472 : Rat) / 13348886721758810551055418930096615395409648658543421704735734154726984375)
def q11EdgeS002G009082P01LogH3 : Rat := ((1537984577398543226366201044044102078803638085477 : Rat) / 10764554108894306903788667943241494204804343054375)
def q11EdgeS002G009082P01LogH4 : Rat := ((1240240114812458264031484 : Rat) / 11160701992901181682287225)
def q11EdgeS002G009082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P01LogP1 : Rat := ((198141290374933752561 : Rat) / 1240077999211242409143025)
def q11EdgeS002G009082P01LogP2 : Rat := ((39259970951443814934530006189473174058721 : Rat) / 1537793444127758129112666849034499172114906150625)
def q11EdgeS002G009082P01LogP3 : Rat := ((7779021304401493087909724024447148883863248215569783498134481 : Rat) / 1906983817394115793007916990013802199344235522649060243533676307818140625)
def q11EdgeS002G009082P01LogP4 : Rat := ((1541345319108212167275732991369245904758588619467505419559244652538384504356155841 : Rat) / 2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625)
def q11EdgeS002G009082P01LogP5 : Rat := ((305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801 : Rat) / 2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625)
def q11EdgeS002G009082P01LogP6 : Rat := ((60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361 : Rat) / 3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625)
theorem q11EdgeS002G009082P01LogH6_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 6 0 = q11EdgeS002G009082P01LogH6 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G009082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G009082P01LogH5_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 5 1 = q11EdgeS002G009082P01LogH5 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198141290374933752561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1240077999211242409143025 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH6)) = q11EdgeS002G009082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 5 0 q11EdgeS002G009082P01LogH6 q11EdgeS002G009082P01LogH5 q11EdgeS002G009082P01LogH6_exact hBridge32
theorem q11EdgeS002G009082P01LogH4_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 4 2 = q11EdgeS002G009082P01LogH4 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH4 = N3.frac (1240240114812458264031484) (11160701992901181682287225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198141290374933752561 : Int) * (1 : Int) * (1240077999211242409143025 : Int) = (18012844579539432051 : Int) * 1240077999211242409143025 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH5) = N3.frac (18012844579539432051) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11160701992901181682287225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1240077999211242409143025 + (18012844579539432051 : Int) * 9) * (11160701992901181682287225 : Int) = (1240240114812458264031484 : Int) * 9 * 1240077999211242409143025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH5)) = N3.frac (1240240114812458264031484) (11160701992901181682287225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11160701992901181682287225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11160701992901181682287225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1240240114812458264031484 : Int) * 11160701992901181682287225 = (1240240114812458264031484 : Int) * 11160701992901181682287225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH5)) = q11EdgeS002G009082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 4 1 q11EdgeS002G009082P01LogH5 q11EdgeS002G009082P01LogH4 q11EdgeS002G009082P01LogH5_exact hBridge32
theorem q11EdgeS002G009082P01LogH3_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 3 3 = q11EdgeS002G009082P01LogH3 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH3 = N3.frac (1537984577398543226366201044044102078803638085477) (10764554108894306903788667943241494204804343054375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P01LogH4 = N3.frac (1240240114812458264031484) (11160701992901181682287225) := rfl
  have hInt19 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11160701992901181682287225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1537793444127758129112666849034499172114906150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198141290374933752561 : Int) * (1240240114812458264031484 : Int) * (1537793444127758129112666849034499172114906150625 : Int) = (27304752969299607647742144228986669818847836 : Int) * 1240077999211242409143025 * 11160701992901181682287225 := rfl
  have hBridge23 : ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH4) = N3.frac (27304752969299607647742144228986669818847836) (1537793444127758129112666849034499172114906150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1537793444127758129112666849034499172114906150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10764554108894306903788667943241494204804343054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1537793444127758129112666849034499172114906150625 + (27304752969299607647742144228986669818847836 : Int) * 7) * (10764554108894306903788667943241494204804343054375 : Int) = (1537984577398543226366201044044102078803638085477 : Int) * 7 * 1537793444127758129112666849034499172114906150625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH4)) = N3.frac (1537984577398543226366201044044102078803638085477) (10764554108894306903788667943241494204804343054375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10764554108894306903788667943241494204804343054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10764554108894306903788667943241494204804343054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1537984577398543226366201044044102078803638085477 : Int) * 10764554108894306903788667943241494204804343054375 = (1537984577398543226366201044044102078803638085477 : Int) * 10764554108894306903788667943241494204804343054375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH4)) = q11EdgeS002G009082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 3 2 q11EdgeS002G009082P01LogH4 q11EdgeS002G009082P01LogH3 q11EdgeS002G009082P01LogH4_exact hBridge32
theorem q11EdgeS002G009082P01LogH2_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 2 4 = q11EdgeS002G009082P01LogH2 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH2 = N3.frac (2670082082600504604739061726665705572118136777447219472957323660231053472) (13348886721758810551055418930096615395409648658543421704735734154726984375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P01LogH3 = N3.frac (1537984577398543226366201044044102078803638085477) (10764554108894306903788667943241494204804343054375) := rfl
  have hInt19 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10764554108894306903788667943241494204804343054375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198141290374933752561 : Int) * (1537984577398543226366201044044102078803638085477 : Int) * (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) = (304738248742494527977940646382493036207045738535132010176829285656597 : Int) * 1240077999211242409143025 * 10764554108894306903788667943241494204804343054375 := rfl
  have hBridge23 : ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH3) = N3.frac (304738248742494527977940646382493036207045738535132010176829285656597) (13348886721758810551055418930096615395409648658543421704735734154726984375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 13348886721758810551055418930096615395409648658543421704735734154726984375 + (304738248742494527977940646382493036207045738535132010176829285656597 : Int) * 5) * (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) = (2670082082600504604739061726665705572118136777447219472957323660231053472 : Int) * 5 * 13348886721758810551055418930096615395409648658543421704735734154726984375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH3)) = N3.frac (2670082082600504604739061726665705572118136777447219472957323660231053472) (13348886721758810551055418930096615395409648658543421704735734154726984375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2670082082600504604739061726665705572118136777447219472957323660231053472 : Int) * 13348886721758810551055418930096615395409648658543421704735734154726984375 = (2670082082600504604739061726665705572118136777447219472957323660231053472 : Int) * 13348886721758810551055418930096615395409648658543421704735734154726984375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH3)) = q11EdgeS002G009082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 2 3 q11EdgeS002G009082P01LogH3 q11EdgeS002G009082P01LogH2 q11EdgeS002G009082P01LogH3_exact hBridge32
theorem q11EdgeS002G009082P01LogH1_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 1 5 = q11EdgeS002G009082P01LogH1 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH1 = N3.frac (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751) (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P01LogH2 = N3.frac (2670082082600504604739061726665705572118136777447219472957323660231053472) (13348886721758810551055418930096615395409648658543421704735734154726984375) := rfl
  have hInt19 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13348886721758810551055418930096615395409648658543421704735734154726984375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (16553660737616186539254559626100049762574703825129450783624653865789231255602200919160186315234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198141290374933752561 : Int) * (2670082082600504604739061726665705572118136777447219472957323660231053472 : Int) * (16553660737616186539254559626100049762574703825129450783624653865789231255602200919160186315234375 : Int) = (529053509253454431909234960798146778216660722020855408460633936096944653138919518559207941792 : Int) * 1240077999211242409143025 * 13348886721758810551055418930096615395409648658543421704735734154726984375 := rfl
  have hBridge23 : ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH2) = N3.frac (529053509253454431909234960798146778216660722020855408460633936096944653138919518559207941792) (16553660737616186539254559626100049762574703825129450783624653865789231255602200919160186315234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16553660737616186539254559626100049762574703825129450783624653865789231255602200919160186315234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 16553660737616186539254559626100049762574703825129450783624653865789231255602200919160186315234375 + (529053509253454431909234960798146778216660722020855408460633936096944653138919518559207941792 : Int) * 3) * (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 : Int) = (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751 : Int) * 3 * 16553660737616186539254559626100049762574703825129450783624653865789231255602200919160186315234375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH2)) = N3.frac (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751) (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751 : Int) * 49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 = (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751 : Int) * 49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH2)) = q11EdgeS002G009082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 1 4 q11EdgeS002G009082P01LogH2 q11EdgeS002G009082P01LogH1 q11EdgeS002G009082P01LogH2_exact hBridge32
theorem q11EdgeS002G009082P01LogH0_exact : hsum (q11EdgeS002G009082P01LogY ^ 2) 0 6 = q11EdgeS002G009082P01LogH0 := by
  have hBridge1 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt2 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge6 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge8 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G009082P01LogH0 = N3.frac (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812) (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G009082P01LogH1 = N3.frac (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751) (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125) := rfl
  have hInt19 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (198141290374933752561 : Int) * (16555247898143946902550287330982444202909353807295513349850035767597522089561617677715863939059751 : Int) * (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) = (1093426060338383821330512046917410090577168653417516321016148890818686254858214503237950925896461208003520488142757437 : Int) * 1240077999211242409143025 * 49660982212848559617763678878300149287724111475388352350873961597367693766806602757480558945703125 := rfl
  have hBridge23 : ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH1) = N3.frac (1093426060338383821330512046917410090577168653417516321016148890818686254858214503237950925896461208003520488142757437) (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 + (1093426060338383821330512046917410090577168653417516321016148890818686254858214503237950925896461208003520488142757437 : Int) * 1) * (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) = (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812 : Int) * 1 * 20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH1)) = N3.frac (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812) (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812 : Int) * 20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 = (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812 : Int) * 20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G009082P01LogY ^ 2) * q11EdgeS002G009082P01LogH1)) = q11EdgeS002G009082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 0 5 q11EdgeS002G009082P01LogH1 q11EdgeS002G009082P01LogH0 q11EdgeS002G009082P01LogH1_exact hBridge32
theorem q11EdgeS002G009082P01LogP0_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P01LogP0 := by
  have hBridge1 : q11EdgeS002G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G009082P01LogP1_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P01LogP1 := by
  have hBridge1 : q11EdgeS002G009082P01LogP1 = N3.frac (198141290374933752561) (1240077999211242409143025) := rfl
  have hBridge2 : q11EdgeS002G009082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt4 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge8 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge10 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (198141290374933752561 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1 * 1240077999211242409143025 := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogP0 * (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198141290374933752561 : Int) * 1240077999211242409143025 = (198141290374933752561 : Int) * 1240077999211242409143025 := rfl
  have hBridge19 : (q11EdgeS002G009082P01LogP0 * (q11EdgeS002G009082P01LogY ^ 2)) = q11EdgeS002G009082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 0 q11EdgeS002G009082P01LogP0 q11EdgeS002G009082P01LogP1 q11EdgeS002G009082P01LogP0_exact hBridge19
theorem q11EdgeS002G009082P01LogP2_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P01LogP2 := by
  have hBridge1 : q11EdgeS002G009082P01LogP2 = N3.frac (39259970951443814934530006189473174058721) (1537793444127758129112666849034499172114906150625) := rfl
  have hBridge2 : q11EdgeS002G009082P01LogP1 = N3.frac (198141290374933752561) (1240077999211242409143025) := rfl
  have hBridge3 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt4 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge8 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge10 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge9.trans hBridge8
  have hInt11 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1537793444127758129112666849034499172114906150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198141290374933752561 : Int) * (198141290374933752561 : Int) * (1537793444127758129112666849034499172114906150625 : Int) = (39259970951443814934530006189473174058721 : Int) * 1240077999211242409143025 * 1240077999211242409143025 := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogP1 * (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (39259970951443814934530006189473174058721) (1537793444127758129112666849034499172114906150625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1537793444127758129112666849034499172114906150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1537793444127758129112666849034499172114906150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39259970951443814934530006189473174058721 : Int) * 1537793444127758129112666849034499172114906150625 = (39259970951443814934530006189473174058721 : Int) * 1537793444127758129112666849034499172114906150625 := rfl
  have hBridge19 : (q11EdgeS002G009082P01LogP1 * (q11EdgeS002G009082P01LogY ^ 2)) = q11EdgeS002G009082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 1 q11EdgeS002G009082P01LogP1 q11EdgeS002G009082P01LogP2 q11EdgeS002G009082P01LogP1_exact hBridge19
theorem q11EdgeS002G009082P01LogP3_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P01LogP3 := by
  have hBridge1 : q11EdgeS002G009082P01LogP3 = N3.frac (7779021304401493087909724024447148883863248215569783498134481) (1906983817394115793007916990013802199344235522649060243533676307818140625) := rfl
  have hBridge2 : q11EdgeS002G009082P01LogP2 = N3.frac (39259970951443814934530006189473174058721) (1537793444127758129112666849034499172114906150625) := rfl
  have hBridge3 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt4 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge8 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge10 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge9.trans hBridge8
  have hInt11 : (1537793444127758129112666849034499172114906150625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1906983817394115793007916990013802199344235522649060243533676307818140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39259970951443814934530006189473174058721 : Int) * (198141290374933752561 : Int) * (1906983817394115793007916990013802199344235522649060243533676307818140625 : Int) = (7779021304401493087909724024447148883863248215569783498134481 : Int) * 1537793444127758129112666849034499172114906150625 * 1240077999211242409143025 := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogP2 * (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (7779021304401493087909724024447148883863248215569783498134481) (1906983817394115793007916990013802199344235522649060243533676307818140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1906983817394115793007916990013802199344235522649060243533676307818140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1906983817394115793007916990013802199344235522649060243533676307818140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7779021304401493087909724024447148883863248215569783498134481 : Int) * 1906983817394115793007916990013802199344235522649060243533676307818140625 = (7779021304401493087909724024447148883863248215569783498134481 : Int) * 1906983817394115793007916990013802199344235522649060243533676307818140625 := rfl
  have hBridge19 : (q11EdgeS002G009082P01LogP2 * (q11EdgeS002G009082P01LogY ^ 2)) = q11EdgeS002G009082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 2 q11EdgeS002G009082P01LogP2 q11EdgeS002G009082P01LogP3 q11EdgeS002G009082P01LogP2_exact hBridge19
theorem q11EdgeS002G009082P01LogP4_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P01LogP4 := by
  have hBridge1 : q11EdgeS002G009082P01LogP4 = N3.frac (1541345319108212167275732991369245904758588619467505419559244652538384504356155841) (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625) := rfl
  have hBridge2 : q11EdgeS002G009082P01LogP3 = N3.frac (7779021304401493087909724024447148883863248215569783498134481) (1906983817394115793007916990013802199344235522649060243533676307818140625) := rfl
  have hBridge3 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt4 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge8 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge10 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge9.trans hBridge8
  have hInt11 : (1906983817394115793007916990013802199344235522649060243533676307818140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7779021304401493087909724024447148883863248215569783498134481 : Int) * (198141290374933752561 : Int) * (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 : Int) = (1541345319108212167275732991369245904758588619467505419559244652538384504356155841 : Int) * 1906983817394115793007916990013802199344235522649060243533676307818140625 * 1240077999211242409143025 := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogP3 * (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (1541345319108212167275732991369245904758588619467505419559244652538384504356155841) (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1541345319108212167275732991369245904758588619467505419559244652538384504356155841 : Int) * 2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 = (1541345319108212167275732991369245904758588619467505419559244652538384504356155841 : Int) * 2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 := rfl
  have hBridge19 : (q11EdgeS002G009082P01LogP3 * (q11EdgeS002G009082P01LogY ^ 2)) = q11EdgeS002G009082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 3 q11EdgeS002G009082P01LogP3 q11EdgeS002G009082P01LogP4 q11EdgeS002G009082P01LogP3_exact hBridge19
theorem q11EdgeS002G009082P01LogP5_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P01LogP5 := by
  have hBridge1 : q11EdgeS002G009082P01LogP5 = N3.frac (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801) (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625) := rfl
  have hBridge2 : q11EdgeS002G009082P01LogP4 = N3.frac (1541345319108212167275732991369245904758588619467505419559244652538384504356155841) (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625) := rfl
  have hBridge3 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt4 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge8 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge10 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge9.trans hBridge8
  have hInt11 : (2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1541345319108212167275732991369245904758588619467505419559244652538384504356155841 : Int) * (198141290374933752561 : Int) * (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 : Int) = (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801 : Int) * 2364808676802312362750651375157149966082100546447064397660664837969890179371742988451455187890625 * 1240077999211242409143025 := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogP4 * (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801) (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801 : Int) * 2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 = (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801 : Int) * 2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 := rfl
  have hBridge19 : (q11EdgeS002G009082P01LogP4 * (q11EdgeS002G009082P01LogY ^ 2)) = q11EdgeS002G009082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 4 q11EdgeS002G009082P01LogP4 q11EdgeS002G009082P01LogP5 q11EdgeS002G009082P01LogP4_exact hBridge19
theorem q11EdgeS002G009082P01LogP6_exact : (q11EdgeS002G009082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P01LogP6 := by
  have hBridge1 : q11EdgeS002G009082P01LogP6 = N3.frac (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361) (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625) := rfl
  have hBridge2 : q11EdgeS002G009082P01LogP5 = N3.frac (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801) (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625) := rfl
  have hBridge3 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hInt4 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge8 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge10 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge9.trans hBridge8
  have hInt11 : (2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (305404150441465192903283526513910464742025080280529874804480231436509604444028414087722450706648858801 : Int) * (198141290374933752561 : Int) * (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 : Int) = (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361 : Int) * 2932547212446397115422839534529057028971780140696184762785764238274924826274832981667733296351563395228207631763681640625 * 1240077999211242409143025 := rfl
  have hBridge15 : (q11EdgeS002G009082P01LogP5 * (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361) (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361 : Int) * 3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 = (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361 : Int) * 3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 := rfl
  have hBridge19 : (q11EdgeS002G009082P01LogP5 * (q11EdgeS002G009082P01LogY ^ 2)) = q11EdgeS002G009082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01LogY ^ 2) 5 q11EdgeS002G009082P01LogP5 q11EdgeS002G009082P01LogP6 q11EdgeS002G009082P01LogP5_exact hBridge19
def q11EdgeS002G009082P01LogPositive : QI := ⟨((1552044922943 : Rat) / 1099511627776), ((1552044922945 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P01LogPositive_exact : logPos q11EdgeS002G009082P01LogArgument q11EdgeS002G009082P01LogK = q11EdgeS002G009082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G009082P01LogArgument q11EdgeS002G009082P01LogK q11EdgeS002G009082P01LogDown q11EdgeS002G009082P01LogUp q11EdgeS002G009082P01LogY q11EdgeS002G009082P01LogH0 q11EdgeS002G009082P01LogP6 q11EdgeS002G009082P01LogPositive
    q11EdgeS002G009082P01LogDown_exact q11EdgeS002G009082P01LogUp_exact q11EdgeS002G009082P01LogY_exact q11EdgeS002G009082P01LogH0_exact q11EdgeS002G009082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01LogDown = N3.frac (563832080807) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G009082P01LogUp = N3.frac (1127664161615) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P01LogY = N3.frac (14076266919) (1113587894695) := rfl
  have hBridge7 : q11EdgeS002G009082P01LogH0 = N3.frac (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812) (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375) := rfl
  have hBridge8 : q11EdgeS002G009082P01LogP6 = N3.frac (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361) (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (563832080807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 563832080806 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G009082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1113587894695 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1113587894694 rfl
  have hInt15 : (0 : Int) * 1113587894695 ≤ (14076266919 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14076266919 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G009082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14076266919 : Int) * (20528923913185118191781207253750316612893038153526710855821365816815292470178689086177371025386840227805456942833914241812 : Int) * (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) = (288970612561835707126074905351848420423842401845892883202676470220634515331286075202544867931041888276596377532091901153301222217228 : Int) * 1113587894695 * 20527830487124779807959876741703399202802460984873293339500349667924473783923830871674133074460943766597453422345771484375 := rfl
  have hBridge21 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0) = N3.frac (288970612561835707126074905351848420423842401845892883202676470220634515331286075202544867931041888276596377532091901153301222217228) (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (288970612561835707126074905351848420423842401845892883202676470220634515331286075202544867931041888276596377532091901153301222217228 : Int) * (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) = (577941225123671414252149810703696840847684803691785766405352940441269030662572150405089735862083776553192755064183802306602444434456 : Int) * 1 * 22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) = N3.frac (577941225123671414252149810703696840847684803691785766405352940441269030662572150405089735862083776553192755064183802306602444434456) (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4049659572790477935839602276587725335526836119590713129100172748545661021070106954269814082577686321037866466337062805078386675790110910477892467552490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14076266919 : Int) * (60513172454332306984678172729509261362878355731232697425254559382239865469561828378112834926596192341149196113207161139361 : Int) * (4049659572790477935839602276587725335526836119590713129100172748545661021070106954269814082577686321037866466337062805078386675790110910477892467552490234375 : Int) = (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * 1113587894695 * 3636587279803034367735766163969602072171918456066863279077370043308758204738996562741199727403423541970084585588943209267746534382697832275390625 := rfl
  have hBridge31 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) = N3.frac (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759) (4049659572790477935839602276587725335526836119590713129100172748545661021070106954269814082577686321037866466337062805078386675790110910477892467552490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1113587894695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (14076266919 : Int) * (14076266919 : Int) * (1240077999211242409143025 : Int) = (198141290374933752561 : Int) * 1113587894695 * 1113587894695 := rfl
  have hBridge36 : (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) = N3.frac (198141290374933752561) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G009082P01LogY ^ 2) = (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogY) := pow_two q11EdgeS002G009082P01LogY
  have hBridge38 : (q11EdgeS002G009082P01LogY ^ 2) = N3.frac (198141290374933752561) (1240077999211242409143025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1240077999211242409143025 - (198141290374933752561 : Int) * 1) * (1240077999211242409143025 : Int) = (1239879857920867475390464 : Int) * 1 * 1240077999211242409143025 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2)) = N3.frac (1239879857920867475390464) (1240077999211242409143025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4049659572790477935839602276587725335526836119590713129100172748545661021070106954269814082577686321037866466337062805078386675790110910477892467552490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1240077999211242409143025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4049012512868567957851693030022478476848906036794436045998893012632199170426711182496502370029088912380852385562687741360688046579261978312913715200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1239879857920867475390464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * 1240077999211242409143025 * (4049012512868567957851693030022478476848906036794436045998893012632199170426711182496502370029088912380852385562687741360688046579261978312913715200000000000 : Int) = (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * 4049659572790477935839602276587725335526836119590713129100172748545661021070106954269814082577686321037866466337062805078386675790110910477892467552490234375 * (1239879857920867475390464 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))) = N3.frac (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759) (4049012512868567957851693030022478476848906036794436045998893012632199170426711182496502370029088912380852385562687741360688046579261978312913715200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4049012512868567957851693030022478476848906036794436045998893012632199170426711182496502370029088912380852385562687741360688046579261978312913715200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * (2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 : Int) = (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * 1 * 4049012512868567957851693030022478476848906036794436045998893012632199170426711182496502370029088912380852385562687741360688046579261978312913715200000000000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2)))) = N3.frac (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759) (2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS002G009082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS002G009082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G009082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G009082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1127664161615 : Int) * 549755813888 - (563832080807 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G009082P01LogUp - q11EdgeS002G009082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1127664161614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (563832080807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1127664161614 : Int) = (1 : Int) * 1099511627776 * (563832080807 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G009082P01LogUp - q11EdgeS002G009082P01LogDown) / q11EdgeS002G009082P01LogDown) = N3.frac (1) (1127664161614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (14171543795039987852480925605078674668971171128780526160996125544212697096493489138737758295101811193332983349469407094762408163027416924095198003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((577941225123671414252149810703696840847684803691785766405352940441269030662572150405089735862083776553192755064183802306602444434456 : Int) * 2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 - (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * 22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625) * (14171543795039987852480925605078674668971171128780526160996125544212697096493489138737758295101811193332983349469407094762408163027416924095198003200000000000 : Int) = (358288842046474898660819222271337997881048660286949951766734337117924589784940543116816905846505969046186222213682381072541721363160849616521879063976022479 : Int) * 22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 * 2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) = N3.frac (358288842046474898660819222271337997881048660286949951766734337117924589784940543116816905846505969046186222213682381072541721363160849616521879063976022479) (14171543795039987852480925605078674668971171128780526160996125544212697096493489138737758295101811193332983349469407094762408163027416924095198003200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G009082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (14171543795039987852480925605078674668971171128780526160996125544212697096493489138737758295101811193332983349469407094762408163027416924095198003200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((358288842046474898660819222271337997881048660286949951766734337117924589784940543116816905846505969046186222213682381072541721363160849616521879063976022479 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 14171543795039987852480925605078674668971171128780526160996125544212697096493489138737758295101811193332983349469407094762408163027416924095198003200000000000) * (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 : Int) = (195353711850331884604336945820919907478548076826180781055701688585136665670185084878735520629123518270430222362235675462366856393462625144053809297039981170023526487 : Int) * 14171543795039987852480925605078674668971171128780526160996125544212697096493489138737758295101811193332983349469407094762408163027416924095198003200000000000 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogK : Rat) * L2.lo)) = N3.frac (195353711850331884604336945820919907478548076826180781055701688585136665670185084878735520629123518270430222362235675462366856393462625144053809297039981170023526487) (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((577941225123671414252149810703696840847684803691785766405352940441269030662572150405089735862083776553192755064183802306602444434456 : Int) * 2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 + (851799567582659891041378002653759150826409453400664873858247229386144094432203566223985121926553775523079591691781341339889593098759 : Int) * 22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625) * (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 : Int) = (71657768409294979732166229493056831023904647915797420878969181370054439818634911715605662372765603979222671601077870565079808895488906911060127503655881021 : Int) * 22859543534813119850111485543825184626373933872109926971265360269920357131305459156626844560478230041048041620138350335620721337890625 * 2024506256434283978925846515011239238424453018397218022999446506316099585213355591248251185014544456190426192781343870680344023289630989156456857600000000000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) = N3.frac (71657768409294979732166229493056831023904647915797420878969181370054439818634911715605662372765603979222671601077870565079808895488906911060127503655881021) (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1127664161614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((71657768409294979732166229493056831023904647915797420878969181370054439818634911715605662372765603979222671601077870565079808895488906911060127503655881021 : Int) * 1127664161614 + (1 : Int) * 2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000) * (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 : Int) = (71657768411808413124384100526092536684441120049210234320187198211232886003517232775537753889283390579233666600022282118957340279473076434418069263655881021 : Int) * 2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 * 1127664161614 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogUp - q11EdgeS002G009082P01LogDown) / q11EdgeS002G009082P01LogDown)) = N3.frac (71657768411808413124384100526092536684441120049210234320187198211232886003517232775537753889283390579233666600022282118957340279473076434418069263655881021) (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G009082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((71657768411808413124384100526092536684441120049210234320187198211232886003517232775537753889283390579233666600022282118957340279473076434418069263655881021 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000) * (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 : Int) = (195353711850454610844468238476673859248529705646193071770273407297986283761538970346013814162257287431831175754585603703664814857653478139611360894504416877779292073 : Int) * 2834308759007997570496185121015734933794234225756105232199225108842539419298697827747551659020362238666596669893881418952481632605483384819039600640000000000 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogUp - q11EdgeS002G009082P01LogDown) / q11EdgeS002G009082P01LogDown)) + ((q11EdgeS002G009082P01LogK : Rat) * L2.hi)) = N3.frac (195353711850454610844468238476673859248529705646193071770273407297986283761538970346013814162257287431831175754585603703664814857653478139611360894504416877779292073) (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1552044922943 : Int) * 138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 ≤ (195353711850331884604336945820919907478548076826180781055701688585136665670185084878735520629123518270430222362235675462366856393462625144053809297039981170023526487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85550505786841898270662635228046443081478384943939037533916474885390608310415958976927088573237516238047751384405457935999853859194088997776570804956623937220902912 rfl
  have hInt114 : (195353711850331884604336945820919907478548076826180781055701688585136665670185084878735520629123518270430222362235675462366856393462625144053809297039981170023526487 : Int) * 1099511627776 < ((1552044922943 : Int)+1) * 138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52843476586595483101221403884049989232693208110558288257061313632311511772528270893558832277366108696844664137756720723789288357870529401590597195043376062779097087 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogK : Rat) * L2.lo))) = N3.frac (1552044922943) 1099511627776 := root129_rdn_cert (1552044922943 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1552044922945 : Int)-1) * 138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 < (195353711850454610844468238476673859248529705646193071770273407297986283761538970346013814162257287431831175754585603703664814857653478139611360894504416877779292073 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82095451470990360781840119273047048274854679794722356402221801492137370016898636113885888728826624324134122248554497264332495517538724215640222108797071249163419647 rfl
  have hInt118 : (195353711850454610844468238476673859248529705646193071770273407297986283761538970346013814162257287431831175754585603703664814857653478139611360894504416877779292073 : Int) * 1099511627776 ≤ (1552044922945 : Int) * 138393982373437381371884039112096432314171593054497325790977788517702120082944229870485920850603624934892415522162178659789142217064618399367168000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 56298530902447020590043919839049384039316913259774969388755987025564750066045593756600032121777000610758293273607681395456646699525894183726945891202928750836580352 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogUp - q11EdgeS002G009082P01LogDown) / q11EdgeS002G009082P01LogDown)) + ((q11EdgeS002G009082P01LogK : Rat) * L2.hi))) = N3.frac (1552044922945) 1099511627776 := root129_rup_cert (1552044922945 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G009082P01LogPositive.lo = N3.frac (1552044922943) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G009082P01LogPositive.hi = N3.frac (1552044922945) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1552044922943 : Int) * 1099511627776 = (1552044922943 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) - ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogK : Rat) * L2.lo))) = q11EdgeS002G009082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1552044922945 : Int) * 1099511627776 = (1552044922945 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogH0)) + ((2 : Rat) * ((q11EdgeS002G009082P01LogY * q11EdgeS002G009082P01LogP6) / ((1 : Rat) - (q11EdgeS002G009082P01LogY ^ 2))))) + ((q11EdgeS002G009082P01LogUp - q11EdgeS002G009082P01LogDown) / q11EdgeS002G009082P01LogDown)) + ((q11EdgeS002G009082P01LogK : Rat) * L2.hi))) = q11EdgeS002G009082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G009082P01LogValue : QI := ⟨((1552044922943 : Rat) / 1099511627776), ((1552044922945 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G009082P01LogValue_exact : logI q11EdgeS002G009082P01LogArgument = q11EdgeS002G009082P01LogValue := by
  refine q11LogI082_exact q11EdgeS002G009082P01LogArgument q11EdgeS002G009082P01LogK q11EdgeS002G009082P01LogPositive q11EdgeS002G009082P01LogValue q11EdgeS002G009082P01LogK_exact q11EdgeS002G009082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01LogArgument = N3.frac (101105830129000544525518034575596801034049) (24645421847852539427617352659752006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24645421847852539427617352659752006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24645421847852539427617352659752006249999 rfl
  have hInt7 : (0 : Int) * 24645421847852539427617352659752006250000 < (101105830129000544525518034575596801034049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101105830129000544525518034575596801034048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G009082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P01LogPositive.lo = N3.frac (1552044922943) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G009082P01LogPositive.hi = N3.frac (1552044922945) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G009082P01LogValue.lo = N3.frac (1552044922943) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G009082P01LogValue.hi = N3.frac (1552044922945) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1552044922943 : Int) * 1099511627776 = (1552044922943 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G009082P01LogPositive.lo = q11EdgeS002G009082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1552044922945 : Int) * 1099511627776 = (1552044922945 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G009082P01LogPositive.hi = q11EdgeS002G009082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G009082P01AtanMagnitude : Rat := ((317018335075517787743 : Rat) / 24600921831250000000)
def q11EdgeS002G009082P01AtanReduced : Rat := ((24600921831250000000 : Rat) / 317018335075517787743)
def q11EdgeS002G009082P01AtanRatio : Rat := ((24600921831250000000 : Rat) / 317018335075517787743)
def q11EdgeS002G009082P01AtanDown : Rat := ((21330784859 : Rat) / 274877906944)
def q11EdgeS002G009082P01AtanUp : Rat := ((85323139437 : Rat) / 1099511627776)
def q11EdgeS002G009082P01AtanIndex : Nat := 0
theorem q11EdgeS002G009082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G009082P01AtanArgument = q11EdgeS002G009082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS002G009082P01AtanArgument = N3.frac (317018335075517787743) (24600921831250000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt5 : (0 : Int) * 24600921831250000000 ≤ (317018335075517787743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317018335075517787743 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G009082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G009082P01AtanMagnitude = N3.frac (317018335075517787743) (24600921831250000000) := rfl
  have hInt8 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317018335075517787743 : Int) * 24600921831250000000 = (317018335075517787743 : Int) * 24600921831250000000 := rfl
  have hBridge11 : q11EdgeS002G009082P01AtanArgument = q11EdgeS002G009082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G009082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS002G009082P01AtanMagnitude = q11EdgeS002G009082P01AtanReduced := by
  have hBridge1 : q11EdgeS002G009082P01AtanMagnitude = N3.frac (317018335075517787743) (24600921831250000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt5 : (1 : Int) * 24600921831250000000 < (317018335075517787743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292417413244267787742 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24600921831250000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24600921831250000000 * (317018335075517787743 : Int) = (24600921831250000000 : Int) * 1 * (317018335075517787743 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G009082P01AtanMagnitude) = N3.frac (24600921831250000000) (317018335075517787743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G009082P01AtanReduced = N3.frac (24600921831250000000) (317018335075517787743) := rfl
  have hInt14 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24600921831250000000 : Int) * 317018335075517787743 = (24600921831250000000 : Int) * 317018335075517787743 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G009082P01AtanMagnitude) = q11EdgeS002G009082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G009082P01AtanIndex_exact : atIdx q11EdgeS002G009082P01AtanReduced = q11EdgeS002G009082P01AtanIndex := by
  have hBridge1 : q11EdgeS002G009082P01AtanReduced = N3.frac (24600921831250000000) (317018335075517787743) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (317018335075517787743 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 317018335075517787742 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24600921831250000000 : Int) * 8 < (1 : Int) * 317018335075517787743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120210960425517787742 rfl
  have hBridge13 : q11EdgeS002G009082P01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G009082P01AtanIndex]
theorem q11EdgeS002G009082P01AtanRatio_exact : (q11EdgeS002G009082P01AtanReduced - (q11EdgeS002G009082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS002G009082P01AtanReduced * ((q11EdgeS002G009082P01AtanIndex : Rat) / 4)) = q11EdgeS002G009082P01AtanRatio := by
  have hBridge1 : q11EdgeS002G009082P01AtanReduced = N3.frac (24600921831250000000) (317018335075517787743) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G009082P01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G009082P01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G009082P01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24600921831250000000 : Int) * 1 - (0 : Int) * 317018335075517787743) * (317018335075517787743 : Int) = (24600921831250000000 : Int) * 317018335075517787743 * 1 := rfl
  have hBridge16 : (q11EdgeS002G009082P01AtanReduced - ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (24600921831250000000) (317018335075517787743) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24600921831250000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 317018335075517787743 * 1 := rfl
  have hBridge22 : (q11EdgeS002G009082P01AtanReduced * ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G009082P01AtanReduced * ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24600921831250000000 : Int) * 1 * (317018335075517787743 : Int) = (24600921831250000000 : Int) * 317018335075517787743 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P01AtanReduced - ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P01AtanReduced * ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24600921831250000000) (317018335075517787743) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G009082P01AtanRatio = N3.frac (24600921831250000000) (317018335075517787743) := rfl
  have hInt35 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (317018335075517787743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24600921831250000000 : Int) * 317018335075517787743 = (24600921831250000000 : Int) * 317018335075517787743 := rfl
  have hBridge38 : ((q11EdgeS002G009082P01AtanReduced - ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G009082P01AtanReduced * ((q11EdgeS002G009082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G009082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G009082P01AtanDown_exact : rdn q11EdgeS002G009082P01AtanRatio = q11EdgeS002G009082P01AtanDown := by
  have hBridge1 : q11EdgeS002G009082P01AtanRatio = N3.frac (24600921831250000000) (317018335075517787743) := rfl
  have hInt2 : 0 < (317018335075517787743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (85323139436 : Int) * 317018335075517787743 ≤ (24600921831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50848491305759267052 rfl
  have hInt4 : (24600921831250000000 : Int) * 1099511627776 < ((85323139436 : Int)+1) * 317018335075517787743 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 266169843769758520690 rfl
  have hBridge5 : (rdn q11EdgeS002G009082P01AtanRatio) = N3.frac (85323139436) 1099511627776 := root129_rdn_cert (85323139436 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85323139436 : Int) * 274877906944 = (21330784859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G009082P01AtanRatio) = q11EdgeS002G009082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G009082P01AtanUp_exact : rup q11EdgeS002G009082P01AtanRatio = q11EdgeS002G009082P01AtanUp := by
  have hBridge1 : q11EdgeS002G009082P01AtanRatio = N3.frac (24600921831250000000) (317018335075517787743) := rfl
  have hInt2 : 0 < (317018335075517787743 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((85323139437 : Int)-1) * 317018335075517787743 < (24600921831250000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50848491305759267051 rfl
  have hInt4 : (24600921831250000000 : Int) * 1099511627776 ≤ (85323139437 : Int) * 317018335075517787743 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 266169843769758520691 rfl
  have hBridge5 : (rup q11EdgeS002G009082P01AtanRatio) = N3.frac (85323139437) 1099511627776 := root129_rup_cert (85323139437 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G009082P01AtanUp = N3.frac (85323139437) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (85323139437 : Int) * 1099511627776 = (85323139437 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G009082P01AtanRatio) = q11EdgeS002G009082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G009082P01AtanH0 : Rat := ((8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS002G009082P01AtanH1 : Rat := ((37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS002G009082P01AtanH2 : Rat := ((297652067167556838030232566529199596418385760789597311204844131102613933 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS002G009082P01AtanH3 : Rat := ((562555945405075230952459821912772945909617198415 : Rat) / (693 * 2 ^ 152))
def q11EdgeS002G009082P01AtanH4 : Rat := ((827041479540749064761567 : Rat) / (99 * 2 ^ 76))
def q11EdgeS002G009082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G009082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G009082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G009082P01AtanP1 : Rat := ((455002382700943649881 : Rat) / (1 * 2 ^ 76))
def q11EdgeS002G009082P01AtanP2 : Rat := ((207027168263535985178580033392497911314161 : Rat) / (1 * 2 ^ 152))
def q11EdgeS002G009082P01AtanP3 : Rat := ((94197854843738055946141452905285098764976349931719056581264841 : Rat) / (1 * 2 ^ 228))
def q11EdgeS002G009082P01AtanP4 : Rat := ((42860248399218441424674012633233305085312305915801796231052499880604993534039133921 : Rat) / (1 * 2 ^ 304))
def q11EdgeS002G009082P01AtanP5 : Rat := ((19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401 : Rat) / (1 * 2 ^ 380))
def q11EdgeS002G009082P01AtanP6 : Rat := ((8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS002G009082P01AtanH6_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 6 0 = q11EdgeS002G009082P01AtanH6 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G009082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G009082P01AtanH5_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 5 1 = q11EdgeS002G009082P01AtanH5 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-455002382700943649881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH6)) = q11EdgeS002G009082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P01AtanDown ^ 2) 5 0 q11EdgeS002G009082P01AtanH6 q11EdgeS002G009082P01AtanH5 q11EdgeS002G009082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f81230e977a849c : q11EdgeS002G009082P01AtanH4 = N3.frac (827041479540749064761567) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanH4_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 4 2 = q11EdgeS002G009082P01AtanH4 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH4 = N3.frac (827041479540749064761567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5f81230e977a849c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-455002382700943649881 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-455002382700943649881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH5) = N3.frac (-455002382700943649881) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-455002382700943649881 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (827041479540749064761567 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH5)) = N3.frac (827041479540749064761567) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (827041479540749064761567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (827041479540749064761567 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH5)) = q11EdgeS002G009082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P01AtanDown ^ 2) 4 1 q11EdgeS002G009082P01AtanH5 q11EdgeS002G009082P01AtanH4 q11EdgeS002G009082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_472380232d120caf : q11EdgeS002G009082P01AtanH3 = N3.frac (562555945405075230952459821912772945909617198415) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanH3_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 3 3 = q11EdgeS002G009082P01AtanH3 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH3 = N3.frac (562555945405075230952459821912772945909617198415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_472380232d120caf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P01AtanH4 = N3.frac (827041479540749064761567) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_5f81230e977a849c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-455002382700943649881 : Int) * (827041479540749064761567 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-376305843783554563803060284175304013992923527 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH4) = N3.frac (-376305843783554563803060284175304013992923527) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-376305843783554563803060284175304013992923527 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562555945405075230952459821912772945909617198415 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH4)) = N3.frac (562555945405075230952459821912772945909617198415) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562555945405075230952459821912772945909617198415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562555945405075230952459821912772945909617198415 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH4)) = q11EdgeS002G009082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P01AtanDown ^ 2) 3 2 q11EdgeS002G009082P01AtanH4 q11EdgeS002G009082P01AtanH3 q11EdgeS002G009082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ab9402cd455d1ed8 : q11EdgeS002G009082P01AtanH2 = N3.frac (297652067167556838030232566529199596418385760789597311204844131102613933) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanH2_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 2 4 = q11EdgeS002G009082P01AtanH2 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH2 = N3.frac (297652067167556838030232566529199596418385760789597311204844131102613933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ab9402cd455d1ed8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P01AtanH3 = N3.frac (562555945405075230952459821912772945909617198415) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_472380232d120caf
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-455002382700943649881 : Int) * (562555945405075230952459821912772945909617198415 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-255964295561891202607059351134813698180579313506511293126539868138615 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH3) = N3.frac (-255964295561891202607059351134813698180579313506511293126539868138615) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-255964295561891202607059351134813698180579313506511293126539868138615 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297652067167556838030232566529199596418385760789597311204844131102613933 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH3)) = N3.frac (297652067167556838030232566529199596418385760789597311204844131102613933) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297652067167556838030232566529199596418385760789597311204844131102613933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297652067167556838030232566529199596418385760789597311204844131102613933 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH3)) = q11EdgeS002G009082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P01AtanDown ^ 2) 2 3 q11EdgeS002G009082P01AtanH3 q11EdgeS002G009082P01AtanH2 q11EdgeS002G009082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a058cbdc124c2113 : q11EdgeS002G009082P01AtanH1 = N3.frac (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanH1_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 1 5 = q11EdgeS002G009082P01AtanH1 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH1 = N3.frac (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a058cbdc124c2113
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P01AtanH2 = N3.frac (297652067167556838030232566529199596418385760789597311204844131102613933) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_ab9402cd455d1ed8
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-455002382700943649881 : Int) * (297652067167556838030232566529199596418385760789597311204844131102613933 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-135432399777099680779195861423190050730051511029204467721098685402556888844156689136664391973 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH2) = N3.frac (-135432399777099680779195861423190050730051511029204467721098685402556888844156689136664391973) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-135432399777099680779195861423190050730051511029204467721098685402556888844156689136664391973 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH2)) = N3.frac (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH2)) = q11EdgeS002G009082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P01AtanDown ^ 2) 1 4 q11EdgeS002G009082P01AtanH2 q11EdgeS002G009082P01AtanH1 q11EdgeS002G009082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ce7b4d690d9810f4 : q11EdgeS002G009082P01AtanH0 = N3.frac (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanH0_exact : hsum (-q11EdgeS002G009082P01AtanDown ^ 2) 0 6 = q11EdgeS002G009082P01AtanH0 := by
  have hBridge1 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge8 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (-455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G009082P01AtanH0 = N3.frac (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ce7b4d690d9810f4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G009082P01AtanH1 = N3.frac (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_a058cbdc124c2113
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-455002382700943649881 : Int) * (37508992442884203193461680460382118365501084403917297444034776818666409530782305641132519116507 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17066680934224001469471171248260186743520922494426312563583570867822847194264734177647367313019144231598422055685667 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH1) = N3.frac (-17066680934224001469471171248260186743520922494426312563583570867822847194264734177647367313019144231598422055685667) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17066680934224001469471171248260186743520922494426312563583570867822847194264734177647367313019144231598422055685667 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH1)) = N3.frac (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G009082P01AtanDown ^ 2)) * q11EdgeS002G009082P01AtanH1)) = q11EdgeS002G009082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G009082P01AtanDown ^ 2) 0 5 q11EdgeS002G009082P01AtanH1 q11EdgeS002G009082P01AtanH0 q11EdgeS002G009082P01AtanH1_exact hBridge33
theorem q11EdgeS002G009082P01AtanP0_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G009082P01AtanP0 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G009082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be1a14d5d769921c : q11EdgeS002G009082P01AtanP1 = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanP1_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G009082P01AtanP1 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP1 = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_be1a14d5d769921c
  have hBridge2 : q11EdgeS002G009082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge10 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (455002382700943649881 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01AtanP0 * (q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (455002382700943649881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (455002382700943649881 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P01AtanP0 * (q11EdgeS002G009082P01AtanDown ^ 2)) = q11EdgeS002G009082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01AtanDown ^ 2) 0 q11EdgeS002G009082P01AtanP0 q11EdgeS002G009082P01AtanP1 q11EdgeS002G009082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ec8b6d011a4b988 : q11EdgeS002G009082P01AtanP2 = N3.frac (207027168263535985178580033392497911314161) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanP2_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G009082P01AtanP2 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP2 = N3.frac (207027168263535985178580033392497911314161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ec8b6d011a4b988
  have hBridge2 : q11EdgeS002G009082P01AtanP1 = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_be1a14d5d769921c
  have hBridge3 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge10 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (455002382700943649881 : Int) * (455002382700943649881 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (207027168263535985178580033392497911314161 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01AtanP1 * (q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (207027168263535985178580033392497911314161) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (207027168263535985178580033392497911314161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (207027168263535985178580033392497911314161 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P01AtanP1 * (q11EdgeS002G009082P01AtanDown ^ 2)) = q11EdgeS002G009082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01AtanDown ^ 2) 1 q11EdgeS002G009082P01AtanP1 q11EdgeS002G009082P01AtanP2 q11EdgeS002G009082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_251829aae11f6b2d : q11EdgeS002G009082P01AtanP3 = N3.frac (94197854843738055946141452905285098764976349931719056581264841) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanP3_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G009082P01AtanP3 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP3 = N3.frac (94197854843738055946141452905285098764976349931719056581264841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_251829aae11f6b2d
  have hBridge2 : q11EdgeS002G009082P01AtanP2 = N3.frac (207027168263535985178580033392497911314161) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ec8b6d011a4b988
  have hBridge3 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge10 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (207027168263535985178580033392497911314161 : Int) * (455002382700943649881 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (94197854843738055946141452905285098764976349931719056581264841 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01AtanP2 * (q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (94197854843738055946141452905285098764976349931719056581264841) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (94197854843738055946141452905285098764976349931719056581264841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (94197854843738055946141452905285098764976349931719056581264841 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P01AtanP2 * (q11EdgeS002G009082P01AtanDown ^ 2)) = q11EdgeS002G009082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01AtanDown ^ 2) 2 q11EdgeS002G009082P01AtanP2 q11EdgeS002G009082P01AtanP3 q11EdgeS002G009082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d4cb07b2453f52a6 : q11EdgeS002G009082P01AtanP4 = N3.frac (42860248399218441424674012633233305085312305915801796231052499880604993534039133921) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanP4_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G009082P01AtanP4 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP4 = N3.frac (42860248399218441424674012633233305085312305915801796231052499880604993534039133921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d4cb07b2453f52a6
  have hBridge2 : q11EdgeS002G009082P01AtanP3 = N3.frac (94197854843738055946141452905285098764976349931719056581264841) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_251829aae11f6b2d
  have hBridge3 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge10 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (94197854843738055946141452905285098764976349931719056581264841 : Int) * (455002382700943649881 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (42860248399218441424674012633233305085312305915801796231052499880604993534039133921 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01AtanP3 * (q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (42860248399218441424674012633233305085312305915801796231052499880604993534039133921) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42860248399218441424674012633233305085312305915801796231052499880604993534039133921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (42860248399218441424674012633233305085312305915801796231052499880604993534039133921 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P01AtanP3 * (q11EdgeS002G009082P01AtanDown ^ 2)) = q11EdgeS002G009082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01AtanDown ^ 2) 3 q11EdgeS002G009082P01AtanP3 q11EdgeS002G009082P01AtanP4 q11EdgeS002G009082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95837c4118d3a96b : q11EdgeS002G009082P01AtanP5 = N3.frac (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanP5_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G009082P01AtanP5 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP5 = N3.frac (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_95837c4118d3a96b
  have hBridge2 : q11EdgeS002G009082P01AtanP4 = N3.frac (42860248399218441424674012633233305085312305915801796231052499880604993534039133921) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_d4cb07b2453f52a6
  have hBridge3 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge10 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42860248399218441424674012633233305085312305915801796231052499880604993534039133921 : Int) * (455002382700943649881 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01AtanP4 * (q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P01AtanP4 * (q11EdgeS002G009082P01AtanDown ^ 2)) = q11EdgeS002G009082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01AtanDown ^ 2) 4 q11EdgeS002G009082P01AtanP4 q11EdgeS002G009082P01AtanP5 q11EdgeS002G009082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0bb0a42a749aab20 : q11EdgeS002G009082P01AtanP6 = N3.frac (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanP6_exact : (q11EdgeS002G009082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G009082P01AtanP6 := by
  have hBridge1 : q11EdgeS002G009082P01AtanP6 = N3.frac (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0bb0a42a749aab20
  have hBridge2 : q11EdgeS002G009082P01AtanP5 = N3.frac (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_95837c4118d3a96b
  have hBridge3 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (21330784859 : Int) * (21330784859 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (455002382700943649881 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G009082P01AtanDown ^ 2) = (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanDown) := pow_two q11EdgeS002G009082P01AtanDown
  have hBridge10 : (q11EdgeS002G009082P01AtanDown ^ 2) = N3.frac (455002382700943649881) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19501515144798696734308611241634454121298269070310114518394049135499756515522984905455795364873894713401 : Int) * (455002382700943649881 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G009082P01AtanP5 * (q11EdgeS002G009082P01AtanDown ^ 2)) = N3.frac (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G009082P01AtanP5 * (q11EdgeS002G009082P01AtanDown ^ 2)) = q11EdgeS002G009082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G009082P01AtanDown ^ 2) 5 q11EdgeS002G009082P01AtanP5 q11EdgeS002G009082P01AtanP6 q11EdgeS002G009082P01AtanP5_exact hBridge19
def q11EdgeS002G009082P01AtanSeries : QI := ⟨((178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Rat) / (45045 * 2 ^ 494)), ((178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G009082P01AtanShifted : QI := ⟨((178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Rat) / (45045 * 2 ^ 494)), ((178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS002G009082P01AtanPositive : QI := ⟨((65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313 : Rat) / (859165191650390625 * 2 ^ 494)), ((65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS002G009082P01AtanValue : QI := ⟨((820978169945 : Rat) / 549755813888), ((410489084973 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_72772012a011a220 : q11EdgeS002G009082P01AtanSeries.lo = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e3f737aaa4f9f538 : q11EdgeS002G009082P01AtanSeries.hi = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanSeries_exact : atser q11EdgeS002G009082P01AtanRatio = q11EdgeS002G009082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G009082P01AtanRatio q11EdgeS002G009082P01AtanDown q11EdgeS002G009082P01AtanUp q11EdgeS002G009082P01AtanH0 q11EdgeS002G009082P01AtanP6 q11EdgeS002G009082P01AtanSeries
    q11EdgeS002G009082P01AtanDown_exact q11EdgeS002G009082P01AtanUp_exact q11EdgeS002G009082P01AtanH0_exact q11EdgeS002G009082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01AtanDown = N3.frac (21330784859) (274877906944) := rfl
  have hBridge5 : q11EdgeS002G009082P01AtanUp = N3.frac (85323139437) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G009082P01AtanH0 = N3.frac (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ce7b4d690d9810f4
  have hBridge7 : q11EdgeS002G009082P01AtanP6 = N3.frac (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_0bb0a42a749aab20
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (21330784859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21330784859 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G009082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (21330784859 : Int) * (8515930285972455402939708450439091177919060113265746981463968719489141273945599938856754668510495399230586952095134173 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (181651476804320791800079077104500517999676362591559820755536577615728592901190774365436988252941239344496964407433846345001886607 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanH0) = N3.frac (181651476804320791800079077104500517999676362591559820755536577615728592901190774365436988252941239344496964407433846345001886607) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (21330784859 : Int) * (8873235857161945128410835940013967477219990859253879004952859454351643286610630166709923359900036137173212222889007382755281 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) = N3.frac (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) / (13 : Rat)) = N3.frac (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((181651476804320791800079077104500517999676362591559820755536577615728592901190774365436988252941239344496964407433846345001886607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanH0) - ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) / (13 : Rat))) = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((181651476804320791800079077104500517999676362591559820755536577615728592901190774365436988252941239344496964407433846345001886607 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (189273085072285905856094670000782969711602608432691042315866440457639034279803027388504679050406098588367202344394571917615565657090379 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (178427567889896097837144711003075521990914193046430306378277600389301867716223482203067421093969117097374828722138865194981979345103225903059478295013411 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanH0) + ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) / (13 : Rat))) = N3.frac (178427567889896097837144711003075521990914193046430306378277600389301867716223482203067421093969117097374828722138865194981979345103225903059478295013411) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((85323139437 : Int) * 274877906944 - (21330784859 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS002G009082P01AtanUp - q11EdgeS002G009082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((178427567889896097837144711003075521990914193046430306378277600389301867716223482203067421093969117097374828722138865194981979345103225903059478295013411 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanH0) + ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P01AtanUp - q11EdgeS002G009082P01AtanDown)) = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G009082P01AtanSeries.lo = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_72772012a011a220
  have hBridge52 : q11EdgeS002G009082P01AtanSeries.hi = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3f737aaa4f9f538
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanH0) - ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) / (13 : Rat))) = q11EdgeS002G009082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanH0) + ((q11EdgeS002G009082P01AtanDown * q11EdgeS002G009082P01AtanP6) / (13 : Rat))) + (q11EdgeS002G009082P01AtanUp - q11EdgeS002G009082P01AtanDown)) = q11EdgeS002G009082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_81e19d5b24ace791 : q11EdgeS002G009082P01AtanShifted.lo = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_36122d4f6d218b31 : q11EdgeS002G009082P01AtanShifted.hi = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanShifted_exact : atanS q11EdgeS002G009082P01AtanReduced = q11EdgeS002G009082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G009082P01AtanReduced q11EdgeS002G009082P01AtanRatio q11EdgeS002G009082P01AtanIndex q11EdgeS002G009082P01AtanSeries q11EdgeS002G009082P01AtanShifted
    q11EdgeS002G009082P01AtanIndex_exact q11EdgeS002G009082P01AtanRatio_exact q11EdgeS002G009082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01AtanSeries.lo = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_72772012a011a220
  have hBridge5 : q11EdgeS002G009082P01AtanSeries.hi = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_e3f737aaa4f9f538
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G009082P01AtanSeries.lo) = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G009082P01AtanSeries.hi) = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G009082P01AtanShifted.lo = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81e19d5b24ace791
  have hBridge17 : q11EdgeS002G009082P01AtanShifted.hi = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36122d4f6d218b31
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G009082P01AtanSeries.lo) = q11EdgeS002G009082P01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G009082P01AtanSeries.hi) = q11EdgeS002G009082P01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G009082P01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_6dced1bd212b260f : q11EdgeS002G009082P01AtanPositive.lo = N3.frac (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1d9bade04725f051 : q11EdgeS002G009082P01AtanPositive.hi = N3.frac (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS002G009082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G009082P01AtanPositive_exact : atanP q11EdgeS002G009082P01AtanMagnitude = q11EdgeS002G009082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G009082P01AtanMagnitude q11EdgeS002G009082P01AtanReduced q11EdgeS002G009082P01AtanShifted q11EdgeS002G009082P01AtanPositive
    q11EdgeS002G009082P01AtanReduced_exact q11EdgeS002G009082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01AtanMagnitude = N3.frac (317018335075517787743) (24600921831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt7 : (1 : Int) * 24600921831250000000 < (317018335075517787743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 292417413244267787742 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G009082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G009082P01AtanShifted.lo = N3.frac (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_81e19d5b24ace791
  have hBridge24 : q11EdgeS002G009082P01AtanShifted.hi = N3.frac (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_36122d4f6d218b31
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (178427567891991486658642030195702356610198363558427731984175855878926170181637363593983773699167726753656523430022676253270251984144254135402578914502691 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P01AtanShifted.hi) = N3.frac (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (178427567889894786174665160061747939254851087620450204972201161840378618761791110764559862058989314759949009407875647810269732690719836827189474658686941 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P01AtanShifted.lo) = N3.frac (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G009082P01AtanPositive.lo = N3.frac (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6dced1bd212b260f
  have hBridge46 : q11EdgeS002G009082P01AtanPositive.hi = N3.frac (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d9bade04725f051
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G009082P01AtanShifted.hi) = q11EdgeS002G009082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G009082P01AtanShifted.lo) = q11EdgeS002G009082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G009082P01AtanValue_exact : atanI q11EdgeS002G009082P01AtanArgument = q11EdgeS002G009082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G009082P01AtanArgument q11EdgeS002G009082P01AtanMagnitude q11EdgeS002G009082P01AtanPositive q11EdgeS002G009082P01AtanValue
    q11EdgeS002G009082P01AtanMagnitude_exact q11EdgeS002G009082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01AtanArgument = N3.frac (317018335075517787743) (24600921831250000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24600921831250000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24600921831249999999 rfl
  have hInt7 : (0 : Int) * 24600921831250000000 ≤ (317018335075517787743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317018335075517787743 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G009082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G009082P01AtanPositive.lo = N3.frac (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_6dced1bd212b260f
  have hBridge10 : q11EdgeS002G009082P01AtanPositive.hi = N3.frac (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1d9bade04725f051
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1641956339890 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6341529216526777468068594263056347932563618265470554255188453640123771163206911448051247802778344086774037098585957570023237119589127359597254225051384978296052645888 rfl
  have hInt13 : (65623034667824958012573896749654124303532133362168041089740564969323544696039624588510721314028542936632856953280293841330109842900064197005412778037183647583380102313 : Int) * 1099511627776 < ((1641956339890 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 37601959361280681926488920491954019643200632777136828710577397999352750704023195538923498576126342113505464186527717845078467275558854144034571080548615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS002G009082P01AtanPositive.lo) = N3.frac (1641956339890) 1099511627776 := root129_rdn_cert (1641956339890 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1641956339892 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6369037014031812906844536704183267053286770029953920168137091432804467526275700195176041546166833456602651706545526548161674456261363479396199656746226466087675887615 rfl
  have hInt17 : (65623034667864949400808920095671869817274087423407569074545783434439298274607586781839632999753594457165484477406320347797673259921038482822168558310190515245582197591 : Int) * 1099511627776 ≤ (1641956339892 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 37574451563775646487712978050827100522477481012653462797628760206672054340954406791798704832737852743676849578568148866940029938886618024235625648853773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS002G009082P01AtanPositive.hi) = N3.frac (1641956339892) 1099511627776 := root129_rup_cert (1641956339892 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G009082P01AtanValue.lo = N3.frac (820978169945) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G009082P01AtanValue.hi = N3.frac (410489084973) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1641956339890 : Int) * 549755813888 = (820978169945 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G009082P01AtanPositive.lo) = q11EdgeS002G009082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1641956339892 : Int) * 274877906944 = (410489084973 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G009082P01AtanPositive.hi) = q11EdgeS002G009082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G009082P01 : EV := ⟨⟨((-395941843465 : Rat) / 1099511627776), ((-197970921731 : Rat) / 549755813888)⟩, ⟨((1552044922943 : Rat) / 2199023255552), ((1552044922945 : Rat) / 2199023255552)⟩, ⟨((820978169945 : Rat) / 549755813888), ((410489084973 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS002G009082P01AtU_exact : edge q11EdgeS002G009082P01U q11EdgeS002G009082Y = q11EdgeS002G009082P01 := by
  refine q11Edge082_exact q11EdgeS002G009082P01U q11EdgeS002G009082Y q11EdgeS002G009082P01LogArgument q11EdgeS002G009082P01AtanArgument q11EdgeS002G009082P01LogValue q11EdgeS002G009082P01AtanValue q11EdgeS002G009082P01
    q11EdgeS002G009082P01LogArgument_exact q11EdgeS002G009082P01AtanArgument_exact q11EdgeS002G009082P01LogValue_exact q11EdgeS002G009082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G009082P01U = N3.frac (317018335075517787743) (156988604197414722500) := rfl
  have hBridge5 : q11EdgeS002G009082Y = N3.frac (9840368732500000) (62795441678965889) := rfl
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
  have hInt17 : 0 < (156988604197414722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156988604197414722499 rfl
  have hInt18 : (0 : Int) * 156988604197414722500 ≤ (317018335075517787743 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 317018335075517787743 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G009082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62795441678965889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62795441678965888 rfl
  have hInt22 : (0 : Int) * 62795441678965889 ≤ (9840368732500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9840368732500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G009082P01LogValue.lo = N3.frac (1552044922943) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G009082P01LogValue.hi = N3.frac (1552044922945) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1552044922943 : Int) * (2199023255552 : Int) = (1552044922943 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) = N3.frac (1552044922943) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1552044922945 : Int) * (2199023255552 : Int) = (1552044922945 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) = N3.frac (1552044922945) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G009082P01AtanValue.lo = N3.frac (820978169945) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G009082P01AtanValue.hi = N3.frac (410489084973) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1552044922943 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646978332609 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) - (1 : Rat)) = N3.frac (-646978332609) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (317018335075517787743 : Int) * (-646978332609 : Int) * (345221591486763295173844664320000 : Int) = (-205103993833639758411286517411487 : Int) * 156988604197414722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) - (1 : Rat))) = N3.frac (-205103993833639758411286517411487) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9840368732500000 : Int) * (820978169945 : Int) * (1078817473396135297418264576 : Int) = (252460247299745288897265625 : Int) * 62795441678965889 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.lo) = N3.frac (252460247299745288897265625) (1078817473396135297418264576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1078817473396135297418264576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-205103993833639758411286517411487 : Int) * 1078817473396135297418264576 + (252460247299745288897265625 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (-124316714697721265964161517411487 : Int) * 345221591486763295173844664320000 * 1078817473396135297418264576 := rfl
  have hBridge57 : ((q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.lo)) = N3.frac (-124316714697721265964161517411487) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1552044922945 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-646978332607 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) - (1 : Rat)) = N3.frac (-646978332607) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156988604197414722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (317018335075517787743 : Int) * (-646978332607 : Int) * (345221591486763295173844664320000 : Int) = (-205103993833005721741135481836001 : Int) * 156988604197414722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) - (1 : Rat))) = N3.frac (-205103993833005721741135481836001) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62795441678965889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (9840368732500000 : Int) * (410489084973 : Int) * (539408736698067648709132288 : Int) = (126230123650026400210078125 : Int) * 62795441678965889 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.hi) = N3.frac (126230123650026400210078125) (539408736698067648709132288) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (539408736698067648709132288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (345221591486763295173844664320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-205103993833005721741135481836001 : Int) * 539408736698067648709132288 + (126230123650026400210078125 : Int) * 345221591486763295173844664320000) * (345221591486763295173844664320000 : Int) = (-124316714696988825606685481836001 : Int) * 345221591486763295173844664320000 * 539408736698067648709132288 := rfl
  have hBridge77 : ((q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.hi)) = N3.frac (-124316714696988825606685481836001) (345221591486763295173844664320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-395941843465 : Int) * 345221591486763295173844664320000 ≤ (-124316714697721265964161517411487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134116299043337954332673298137088 rfl
  have hInt80 : (-124316714697721265964161517411487 : Int) * 1099511627776 < ((-395941843465 : Int)+1) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 211105292443425340841171366182911 rfl
  have hBridge81 : (rdn ((q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.lo))) = N3.frac (-395941843465) 1099511627776 := root129_rdn_cert (-395941843465 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (345221591486763295173844664320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-395941843462 : Int)-1) * 345221591486763295173844664320000 < (-124316714696988825606685481836001 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 248999805767122570498880751796223 rfl
  have hInt84 : (-124316714696988825606685481836001 : Int) * 1099511627776 ≤ (-395941843462 : Int) * 345221591486763295173844664320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 96221785719640724674963912523776 rfl
  have hBridge85 : (rup ((q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.hi))) = N3.frac (-395941843462) 1099511627776 := root129_rup_cert (-395941843462 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G009082P01.g.lo = N3.frac (-395941843465) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-395941843465 : Int) * 1099511627776 = (-395941843465 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.lo))) = q11EdgeS002G009082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G009082P01.g.hi = N3.frac (-197970921731) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-395941843462 : Int) * 549755813888 = (-197970921731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G009082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS002G009082Y * q11EdgeS002G009082P01AtanValue.hi))) = q11EdgeS002G009082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G009082P01.l.lo = N3.frac (1552044922943) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1552044922943 : Int) * 2199023255552 = (1552044922943 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.lo) = q11EdgeS002G009082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G009082P01.l.hi = N3.frac (1552044922945) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1552044922945 : Int) * 2199023255552 = (1552044922945 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G009082P01LogValue.hi) = q11EdgeS002G009082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G009082P01.a.lo = N3.frac (820978169945) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (820978169945 : Int) * 549755813888 = (820978169945 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G009082P01AtanValue.lo = q11EdgeS002G009082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G009082P01.a.hi = N3.frac (410489084973) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (410489084973 : Int) * 274877906944 = (410489084973 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS002G009082P01AtanValue.hi = q11EdgeS002G009082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G009082P01_exact : edge (q11EdgeS002G009082X - pinnedEdge 1) q11EdgeS002G009082Y = q11EdgeS002G009082P01 := by
  rw [q11EdgeS002G009082P01U_exact]
  exact q11EdgeS002G009082P01AtU_exact

end Li2Lean.P0.Q11Data
end
