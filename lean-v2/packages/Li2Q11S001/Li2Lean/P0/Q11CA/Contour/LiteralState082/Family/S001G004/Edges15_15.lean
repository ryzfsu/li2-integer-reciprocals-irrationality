/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G004.Coordinates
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
def q11EdgeS001G004082E2U : Rat := ((126216631470720960361 : Rat) / 312864323564914445000)
def q11EdgeS001G004082E2LogArgument : Rat := ((16527684686930739057434400105182133250321 : Rat) / 97884084959731480094819800169658025000000)
def q11EdgeS001G004082E2AtanArgument : Rat := ((126216631470720960361 : Rat) / 24434537587500000000)
theorem q11EdgeS001G004082E2U_exact : q11EdgeS001G004082X - 2 = q11EdgeS001G004082E2U := by
  have hBridge1 : q11EdgeS001G004082X = N3.frac (751945278600549850361) (312864323564914445000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751945278600549850361 : Int) * 1 - (2 : Int) * 312864323564914445000) * (312864323564914445000 : Int) = (126216631470720960361 : Int) * 312864323564914445000 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082X - (2 : Rat)) = N3.frac (126216631470720960361) (312864323564914445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G004082E2U = N3.frac (126216631470720960361) (312864323564914445000) := rfl
  have hInt9 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126216631470720960361 : Int) * 312864323564914445000 = (126216631470720960361 : Int) * 312864323564914445000 := rfl
  have hBridge12 : (q11EdgeS001G004082X - (2 : Rat)) = q11EdgeS001G004082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G004082E2LogArgument_exact : q11EdgeS001G004082E2U ^ 2 + q11EdgeS001G004082Y ^ 2 = q11EdgeS001G004082E2LogArgument := by
  have hBridge1 : q11EdgeS001G004082E2U = N3.frac (126216631470720960361) (312864323564914445000) := rfl
  have hInt2 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126216631470720960361 : Int) * (126216631470720960361 : Int) * (97884084959731480094819800169658025000000 : Int) = (15930638059815788737278150105182133250321 : Int) * 312864323564914445000 * 312864323564914445000 := rfl
  have hBridge6 : (q11EdgeS001G004082E2U * q11EdgeS001G004082E2U) = N3.frac (15930638059815788737278150105182133250321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2U ^ 2) = (q11EdgeS001G004082E2U * q11EdgeS001G004082E2U) := pow_two q11EdgeS001G004082E2U
  have hBridge8 : (q11EdgeS001G004082E2U ^ 2) = N3.frac (15930638059815788737278150105182133250321) (97884084959731480094819800169658025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt10 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4886907517500000 : Int) * (4886907517500000 : Int) * (3915363398389259203792792006786321 : Int) = (23881865084598012806250000000000 : Int) * 62572864712982889 * 62572864712982889 := rfl
  have hBridge14 : (q11EdgeS001G004082Y * q11EdgeS001G004082Y) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G004082Y ^ 2) = (q11EdgeS001G004082Y * q11EdgeS001G004082Y) := pow_two q11EdgeS001G004082Y
  have hBridge16 : (q11EdgeS001G004082Y ^ 2) = N3.frac (23881865084598012806250000000000) (3915363398389259203792792006786321) := hBridge15.trans hBridge14
  have hInt17 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3915363398389259203792792006786321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((15930638059815788737278150105182133250321 : Int) * 3915363398389259203792792006786321 + (23881865084598012806250000000000 : Int) * 97884084959731480094819800169658025000000) * (97884084959731480094819800169658025000000 : Int) = (16527684686930739057434400105182133250321 : Int) * 97884084959731480094819800169658025000000 * 3915363398389259203792792006786321 := rfl
  have hBridge21 : ((q11EdgeS001G004082E2U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = N3.frac (16527684686930739057434400105182133250321) (97884084959731480094819800169658025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G004082E2LogArgument = N3.frac (16527684686930739057434400105182133250321) (97884084959731480094819800169658025000000) := rfl
  have hInt23 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16527684686930739057434400105182133250321 : Int) * 97884084959731480094819800169658025000000 = (16527684686930739057434400105182133250321 : Int) * 97884084959731480094819800169658025000000 := rfl
  have hBridge26 : ((q11EdgeS001G004082E2U ^ 2) + (q11EdgeS001G004082Y ^ 2)) = q11EdgeS001G004082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G004082E2AtanArgument_exact : q11EdgeS001G004082E2U / q11EdgeS001G004082Y = q11EdgeS001G004082E2AtanArgument := by
  have hBridge1 : q11EdgeS001G004082E2U = N3.frac (126216631470720960361) (312864323564914445000) := rfl
  have hBridge2 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
  have hInt3 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4886907517500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126216631470720960361 : Int) * 62572864712982889 * (24434537587500000000 : Int) = (126216631470720960361 : Int) * 312864323564914445000 * (4886907517500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G004082E2U / q11EdgeS001G004082Y) = N3.frac (126216631470720960361) (24434537587500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G004082E2AtanArgument = N3.frac (126216631470720960361) (24434537587500000000) := rfl
  have hInt10 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126216631470720960361 : Int) * 24434537587500000000 = (126216631470720960361 : Int) * 24434537587500000000 := rfl
  have hBridge13 : (q11EdgeS001G004082E2U / q11EdgeS001G004082Y) = q11EdgeS001G004082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G004082E2LogK : Int := -2
def q11EdgeS001G004082E2LogDown : Rat := ((371304109365 : Rat) / 549755813888)
def q11EdgeS001G004082E2LogUp : Rat := ((742608218731 : Rat) / 1099511627776)
def q11EdgeS001G004082E2LogY : Rat := ((-178451704523 : Rat) / 921059923253)
theorem q11EdgeS001G004082E2LogK_exact : logRed q11EdgeS001G004082E2LogArgument = q11EdgeS001G004082E2LogK := by
  have hBridge1 : q11EdgeS001G004082E2LogArgument = N3.frac (16527684686930739057434400105182133250321) (97884084959731480094819800169658025000000) := rfl
  have hInt2 : (97884084959731480094819800169658025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (29589126778335460817320182895272075644081 : Int) * 16527684686930739057434400105182133250321 + (-4996111040473364645242819486064395156723 : Int) * 97884084959731480094819800169658025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G004082E2LogArgument.num = (16527684686930739057434400105182133250321 : Int) ∧ q11EdgeS001G004082E2LogArgument.den = (97884084959731480094819800169658025000000 : Nat) := N3.canonical hInt2 (29589126778335460817320182895272075644081) (-4996111040473364645242819486064395156723) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16527684686930739057434400105182133250321 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16527684686930739057434400105182133250321 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16527684686930739057434400105182133250321 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97884084959731480094819800169658025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97884084959731480094819800169658025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97884084959731480094819800169658025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12235510619966435011852475021207253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16527684686930739057434400105182133250321 : Int) * 8 * (12235510619966435011852475021207253125000 : Int) = (16527684686930739057434400105182133250321 : Int) * 97884084959731480094819800169658025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G004082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16527684686930739057434400105182133250321) (12235510619966435011852475021207253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt41 : 0 < (12235510619966435011852475021207253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12235510619966435011852475021207253124999 rfl
  have hInt42 : (4 : Int) * 12235510619966435011852475021207253125000 < (16527684686930739057434400105182133250321 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 641011580926477124893300230717387250962 rfl
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G004082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS001G004082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G004082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16527684686930739057434400105182133250321 : Int) - (Nat.log2 97884084959731480094819800169658025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS001G004082E2LogArgument (-3) he hBridge43
theorem q11EdgeS001G004082E2LogDown_exact : rdn (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK) = q11EdgeS001G004082E2LogDown := by
  have hInt1 : (-2 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hInt2 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge3 : ((2 : Rat) ^ 2) = 4 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 4) = N3.frac (1) (4) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-2 : Int) = ((1 : Rat) / 4) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 2 = ((1 : Rat) / 4); rw [hBridge3]
  have hBridge6 : pow2z (-2 : Int) = ((1 : Rat) / 4) := hBridge5
  have hBridge7 : pow2z (-2 : Int) = N3.frac (1) (4) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS001G004082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G004082E2LogK]
  have hBridge9 : pow2z q11EdgeS001G004082E2LogK = N3.frac (1) (4) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS001G004082E2LogArgument = N3.frac (16527684686930739057434400105182133250321) (97884084959731480094819800169658025000000) := rfl
  have hInt11 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16527684686930739057434400105182133250321 : Int) * 4 * (24471021239932870023704950042414506250000 : Int) = (16527684686930739057434400105182133250321 : Int) * 97884084959731480094819800169658025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK) = N3.frac (16527684686930739057434400105182133250321) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (24471021239932870023704950042414506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (742608218730 : Int) * 24471021239932870023704950042414506250000 ≤ (16527684686930739057434400105182133250321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5141301330251387905798508387624322016096 rfl
  have hInt19 : (16527684686930739057434400105182133250321 : Int) * 1099511627776 < ((742608218730 : Int)+1) * 24471021239932870023704950042414506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19329719909681482117906441654790184233903 rfl
  have hBridge20 : (rdn (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK)) = N3.frac (742608218730) 1099511627776 := root129_rdn_cert (742608218730 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS001G004082E2LogDown = N3.frac (371304109365) (549755813888) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (742608218730 : Int) * 549755813888 = (371304109365 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK)) = q11EdgeS001G004082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS001G004082E2LogUp_exact : rup (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK) = q11EdgeS001G004082E2LogUp := by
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
  have hBridge15 : pow2z q11EdgeS001G004082E2LogK = pow2z (-2 : Int) := by simp only [q11EdgeS001G004082E2LogK]
  have hBridge16 : pow2z q11EdgeS001G004082E2LogK = N3.frac (1) (4) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS001G004082E2LogArgument = N3.frac (16527684686930739057434400105182133250321) (97884084959731480094819800169658025000000) := rfl
  have hInt18 : (97884084959731480094819800169658025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24471021239932870023704950042414506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16527684686930739057434400105182133250321 : Int) * 4 * (24471021239932870023704950042414506250000 : Int) = (16527684686930739057434400105182133250321 : Int) * 97884084959731480094819800169658025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK) = N3.frac (16527684686930739057434400105182133250321) (24471021239932870023704950042414506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (24471021239932870023704950042414506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((742608218731 : Int)-1) * 24471021239932870023704950042414506250000 < (16527684686930739057434400105182133250321 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5141301330251387905798508387624322016095 rfl
  have hInt26 : (16527684686930739057434400105182133250321 : Int) * 1099511627776 ≤ (742608218731 : Int) * 24471021239932870023704950042414506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19329719909681482117906441654790184233904 rfl
  have hBridge27 : (rup (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK)) = N3.frac (742608218731) 1099511627776 := root129_rup_cert (742608218731 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS001G004082E2LogUp = N3.frac (742608218731) (1099511627776) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (742608218731 : Int) * 1099511627776 = (742608218731 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS001G004082E2LogArgument / pow2z q11EdgeS001G004082E2LogK)) = q11EdgeS001G004082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS001G004082E2LogY_exact : logCoordinate q11EdgeS001G004082E2LogDown = q11EdgeS001G004082E2LogY := by
  have hBridge1 : q11EdgeS001G004082E2LogDown = N3.frac (371304109365) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((371304109365 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-178451704523 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G004082E2LogDown - (1 : Rat)) = N3.frac (-178451704523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((371304109365 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (921059923253 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G004082E2LogDown + (1 : Rat)) = N3.frac (921059923253) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-178451704523 : Int) * 549755813888 * (921059923253 : Int) = (-178451704523 : Int) * 549755813888 * (921059923253 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G004082E2LogDown - (1 : Rat)) / (q11EdgeS001G004082E2LogDown + (1 : Rat))) = N3.frac (-178451704523) (921059923253) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G004082E2LogDown = ((q11EdgeS001G004082E2LogDown - (1 : Rat)) / (q11EdgeS001G004082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G004082E2LogDown = N3.frac (-178451704523) (921059923253) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt23 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-178451704523 : Int) * 921059923253 = (-178451704523 : Int) * 921059923253 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G004082E2LogDown = q11EdgeS001G004082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G004082E2LogH0 : Rat := ((1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212 : Rat) / 1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785)
def q11EdgeS001G004082E2LogH1 : Rat := ((612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963 : Rat) / 1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865)
def q11EdgeS001G004082E2LogH2 : Rat := ((434803301946804004140485774835805836435072106038331902632911296576322387552 : Rat) / 2115585366171315556007780556396738600609077664646684703179387924540856015985)
def q11EdgeS001G004082E2LogH3 : Rat := ((73394408741936977235071567991927328486477318513599 : Rat) / 498752146929525524813150401223624987118957744404133)
def q11EdgeS001G004082E2LogH4 : Rat := ((9618470302075521639039860 : Rat) / 83986786840059402760098891)
def q11EdgeS001G004082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082E2LogP1 : Rat := ((31845010847164098657529 : Rat) / 848351382222822250102009)
def q11EdgeS001G004082E2LogP2 : Rat := ((1014104715855999104467005214803528820028385841 : Rat) / 719700067719373051678427707393398249810905836081)
def q11EdgeS001G004082E2LogP3 : Rat := ((32294175676594557594239864672148002030505359311404736891180931646889 : Rat) / 610558547235588905052750521326620086755866569883603088940660295682786729)
def q11EdgeS001G004082E2LogP4 : Rat := ((1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281 : Rat) / 517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561)
def q11EdgeS001G004082E2LogP5 : Rat := ((32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649 : Rat) / 439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049)
def q11EdgeS001G004082E2LogP6 : Rat := ((1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321 : Rat) / 372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441)
theorem q11EdgeS001G004082E2LogH6_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 6 0 = q11EdgeS001G004082E2LogH6 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G004082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G004082E2LogH5_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 5 1 = q11EdgeS001G004082E2LogH5 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31845010847164098657529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 848351382222822250102009 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH6)) = q11EdgeS001G004082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 5 0 q11EdgeS001G004082E2LogH6 q11EdgeS001G004082E2LogH5 q11EdgeS001G004082E2LogH6_exact hBridge32
theorem q11EdgeS001G004082E2LogH4_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 4 2 = q11EdgeS001G004082E2LogH4 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH4 = N3.frac (9618470302075521639039860) (83986786840059402760098891) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9331865204451044751122099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31845010847164098657529 : Int) * (1 : Int) * (9331865204451044751122099 : Int) = (31845010847164098657529 : Int) * 848351382222822250102009 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH5) = N3.frac (31845010847164098657529) (9331865204451044751122099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9331865204451044751122099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83986786840059402760098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9331865204451044751122099 + (31845010847164098657529 : Int) * 9) * (83986786840059402760098891 : Int) = (9618470302075521639039860 : Int) * 9 * 9331865204451044751122099 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH5)) = N3.frac (9618470302075521639039860) (83986786840059402760098891) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83986786840059402760098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83986786840059402760098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9618470302075521639039860 : Int) * 83986786840059402760098891 = (9618470302075521639039860 : Int) * 83986786840059402760098891 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH5)) = q11EdgeS001G004082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 4 1 q11EdgeS001G004082E2LogH5 q11EdgeS001G004082E2LogH4 q11EdgeS001G004082E2LogH5_exact hBridge32
theorem q11EdgeS001G004082E2LogH3_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 3 3 = q11EdgeS001G004082E2LogH3 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH3 = N3.frac (73394408741936977235071567991927328486477318513599) (498752146929525524813150401223624987118957744404133) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E2LogH4 = N3.frac (9618470302075521639039860) (83986786840059402760098891) := rfl
  have hInt19 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83986786840059402760098891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (71250306704217932116164343031946426731279677772019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31845010847164098657529 : Int) * (9618470302075521639039860 : Int) * (71250306704217932116164343031946426731279677772019 : Int) = (306300291102720731272460708568700250742520105940 : Int) * 848351382222822250102009 * 83986786840059402760098891 := rfl
  have hBridge23 : ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH4) = N3.frac (306300291102720731272460708568700250742520105940) (71250306704217932116164343031946426731279677772019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (71250306704217932116164343031946426731279677772019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (498752146929525524813150401223624987118957744404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 71250306704217932116164343031946426731279677772019 + (306300291102720731272460708568700250742520105940 : Int) * 7) * (498752146929525524813150401223624987118957744404133 : Int) = (73394408741936977235071567991927328486477318513599 : Int) * 7 * 71250306704217932116164343031946426731279677772019 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH4)) = N3.frac (73394408741936977235071567991927328486477318513599) (498752146929525524813150401223624987118957744404133) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (498752146929525524813150401223624987118957744404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (498752146929525524813150401223624987118957744404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73394408741936977235071567991927328486477318513599 : Int) * 498752146929525524813150401223624987118957744404133 = (73394408741936977235071567991927328486477318513599 : Int) * 498752146929525524813150401223624987118957744404133 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH4)) = q11EdgeS001G004082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 3 2 q11EdgeS001G004082E2LogH4 q11EdgeS001G004082E2LogH3 q11EdgeS001G004082E2LogH4_exact hBridge32
theorem q11EdgeS001G004082E2LogH2_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 2 4 = q11EdgeS001G004082E2LogH2 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH2 = N3.frac (434803301946804004140485774835805836435072106038331902632911296576322387552) (2115585366171315556007780556396738600609077664646684703179387924540856015985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E2LogH3 = N3.frac (73394408741936977235071567991927328486477318513599) (498752146929525524813150401223624987118957744404133) := rfl
  have hInt19 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (498752146929525524813150401223624987118957744404133 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (423117073234263111201556111279347720121815532929336940635877584908171203197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31845010847164098657529 : Int) * (73394408741936977235071567991927328486477318513599 : Int) * (423117073234263111201556111279347720121815532929336940635877584908171203197 : Int) = (2337245742508178587785932711291623262651314621798992399406742333630236871 : Int) * 848351382222822250102009 * 498752146929525524813150401223624987118957744404133 := rfl
  have hBridge23 : ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH3) = N3.frac (2337245742508178587785932711291623262651314621798992399406742333630236871) (423117073234263111201556111279347720121815532929336940635877584908171203197) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (423117073234263111201556111279347720121815532929336940635877584908171203197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2115585366171315556007780556396738600609077664646684703179387924540856015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 423117073234263111201556111279347720121815532929336940635877584908171203197 + (2337245742508178587785932711291623262651314621798992399406742333630236871 : Int) * 5) * (2115585366171315556007780556396738600609077664646684703179387924540856015985 : Int) = (434803301946804004140485774835805836435072106038331902632911296576322387552 : Int) * 5 * 423117073234263111201556111279347720121815532929336940635877584908171203197 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH3)) = N3.frac (434803301946804004140485774835805836435072106038331902632911296576322387552) (2115585366171315556007780556396738600609077664646684703179387924540856015985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2115585366171315556007780556396738600609077664646684703179387924540856015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2115585366171315556007780556396738600609077664646684703179387924540856015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (434803301946804004140485774835805836435072106038331902632911296576322387552 : Int) * 2115585366171315556007780556396738600609077664646684703179387924540856015985 = (434803301946804004140485774835805836435072106038331902632911296576322387552 : Int) * 2115585366171315556007780556396738600609077664646684703179387924540856015985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH3)) = q11EdgeS001G004082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 2 3 q11EdgeS001G004082E2LogH3 q11EdgeS001G004082E2LogH2 q11EdgeS001G004082E2LogH3_exact hBridge32
theorem q11EdgeS001G004082E2LogH1_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 1 5 = q11EdgeS001G004082E2LogH1 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH1 = N3.frac (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963) (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E2LogH2 = N3.frac (434803301946804004140485774835805836435072106038331902632911296576322387552) (2115585366171315556007780556396738600609077664646684703179387924540856015985) := rfl
  have hInt19 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2115585366171315556007780556396738600609077664646684703179387924540856015985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31845010847164098657529 : Int) * (434803301946804004140485774835805836435072106038331902632911296576322387552 : Int) * (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) = (13846315866878740366975449380746971978429256136177711924904413098498413479223491054229191260679008 : Int) * 848351382222822250102009 * 2115585366171315556007780556396738600609077664646684703179387924540856015985 := rfl
  have hBridge23 : ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH2) = N3.frac (13846315866878740366975449380746971978429256136177711924904413098498413479223491054229191260679008) (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 + (13846315866878740366975449380746971978429256136177711924904413098498413479223491054229191260679008 : Int) * 3) * (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) = (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963 : Int) * 3 * 1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH2)) = N3.frac (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963) (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963 : Int) * 1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 = (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963 : Int) * 1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH2)) = q11EdgeS001G004082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 1 4 q11EdgeS001G004082E2LogH2 q11EdgeS001G004082E2LogH1 q11EdgeS001G004082E2LogH2_exact hBridge32
theorem q11EdgeS001G004082E2LogH0_exact : hsum (q11EdgeS001G004082E2LogY ^ 2) 0 6 = q11EdgeS001G004082E2LogH0 := by
  have hBridge1 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt2 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge6 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge8 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G004082E2LogH0 = N3.frac (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212) (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G004082E2LogH1 = N3.frac (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963) (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865) := rfl
  have hInt19 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (31845010847164098657529 : Int) * (612099572400815771123800183727189152563371907127973869668685974363266395972403083878329807122216963 : Int) * (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) = (19492317522648484781191135038198797986011791528897704995789122127849404878494256644912133014646910545545858967458571464427 : Int) * 848351382222822250102009 * 1794759769601811092270474203039326541754827952975388473231344683794303947479538778472301847584613865 := rfl
  have hBridge23 : ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH1) = N3.frac (19492317522648484781191135038198797986011791528897704995789122127849404878494256644912133014646910545545858967458571464427) (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 + (19492317522648484781191135038198797986011791528897704995789122127849404878494256644912133014646910545545858967458571464427 : Int) * 1) * (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) = (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212 : Int) * 1 * 1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH1)) = N3.frac (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212) (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212 : Int) * 1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 = (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212 : Int) * 1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G004082E2LogY ^ 2) * q11EdgeS001G004082E2LogH1)) = q11EdgeS001G004082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 0 5 q11EdgeS001G004082E2LogH1 q11EdgeS001G004082E2LogH0 q11EdgeS001G004082E2LogH1_exact hBridge32
theorem q11EdgeS001G004082E2LogP0_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G004082E2LogP0 := by
  have hBridge1 : q11EdgeS001G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G004082E2LogP1_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G004082E2LogP1 := by
  have hBridge1 : q11EdgeS001G004082E2LogP1 = N3.frac (31845010847164098657529) (848351382222822250102009) := rfl
  have hBridge2 : q11EdgeS001G004082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt4 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge8 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge10 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (31845010847164098657529 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 1 * 848351382222822250102009 := rfl
  have hBridge15 : (q11EdgeS001G004082E2LogP0 * (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (31845010847164098657529 : Int) * 848351382222822250102009 = (31845010847164098657529 : Int) * 848351382222822250102009 := rfl
  have hBridge19 : (q11EdgeS001G004082E2LogP0 * (q11EdgeS001G004082E2LogY ^ 2)) = q11EdgeS001G004082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 0 q11EdgeS001G004082E2LogP0 q11EdgeS001G004082E2LogP1 q11EdgeS001G004082E2LogP0_exact hBridge19
theorem q11EdgeS001G004082E2LogP2_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G004082E2LogP2 := by
  have hBridge1 : q11EdgeS001G004082E2LogP2 = N3.frac (1014104715855999104467005214803528820028385841) (719700067719373051678427707393398249810905836081) := rfl
  have hBridge2 : q11EdgeS001G004082E2LogP1 = N3.frac (31845010847164098657529) (848351382222822250102009) := rfl
  have hBridge3 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt4 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge8 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge10 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge9.trans hBridge8
  have hInt11 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (719700067719373051678427707393398249810905836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (31845010847164098657529 : Int) * (31845010847164098657529 : Int) * (719700067719373051678427707393398249810905836081 : Int) = (1014104715855999104467005214803528820028385841 : Int) * 848351382222822250102009 * 848351382222822250102009 := rfl
  have hBridge15 : (q11EdgeS001G004082E2LogP1 * (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (1014104715855999104467005214803528820028385841) (719700067719373051678427707393398249810905836081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (719700067719373051678427707393398249810905836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (719700067719373051678427707393398249810905836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1014104715855999104467005214803528820028385841 : Int) * 719700067719373051678427707393398249810905836081 = (1014104715855999104467005214803528820028385841 : Int) * 719700067719373051678427707393398249810905836081 := rfl
  have hBridge19 : (q11EdgeS001G004082E2LogP1 * (q11EdgeS001G004082E2LogY ^ 2)) = q11EdgeS001G004082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 1 q11EdgeS001G004082E2LogP1 q11EdgeS001G004082E2LogP2 q11EdgeS001G004082E2LogP1_exact hBridge19
theorem q11EdgeS001G004082E2LogP3_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G004082E2LogP3 := by
  have hBridge1 : q11EdgeS001G004082E2LogP3 = N3.frac (32294175676594557594239864672148002030505359311404736891180931646889) (610558547235588905052750521326620086755866569883603088940660295682786729) := rfl
  have hBridge2 : q11EdgeS001G004082E2LogP2 = N3.frac (1014104715855999104467005214803528820028385841) (719700067719373051678427707393398249810905836081) := rfl
  have hBridge3 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt4 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge8 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge10 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge9.trans hBridge8
  have hInt11 : (719700067719373051678427707393398249810905836081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (610558547235588905052750521326620086755866569883603088940660295682786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1014104715855999104467005214803528820028385841 : Int) * (31845010847164098657529 : Int) * (610558547235588905052750521326620086755866569883603088940660295682786729 : Int) = (32294175676594557594239864672148002030505359311404736891180931646889 : Int) * 719700067719373051678427707393398249810905836081 * 848351382222822250102009 := rfl
  have hBridge15 : (q11EdgeS001G004082E2LogP2 * (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (32294175676594557594239864672148002030505359311404736891180931646889) (610558547235588905052750521326620086755866569883603088940660295682786729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (610558547235588905052750521326620086755866569883603088940660295682786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (610558547235588905052750521326620086755866569883603088940660295682786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32294175676594557594239864672148002030505359311404736891180931646889 : Int) * 610558547235588905052750521326620086755866569883603088940660295682786729 = (32294175676594557594239864672148002030505359311404736891180931646889 : Int) * 610558547235588905052750521326620086755866569883603088940660295682786729 := rfl
  have hBridge19 : (q11EdgeS001G004082E2LogP2 * (q11EdgeS001G004082E2LogY ^ 2)) = q11EdgeS001G004082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 2 q11EdgeS001G004082E2LogP2 q11EdgeS001G004082E2LogP3 q11EdgeS001G004082E2LogP2_exact hBridge19
theorem q11EdgeS001G004082E2LogP4_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G004082E2LogP4 := by
  have hBridge1 : q11EdgeS001G004082E2LogP4 = N3.frac (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281) (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561) := rfl
  have hBridge2 : q11EdgeS001G004082E2LogP3 = N3.frac (32294175676594557594239864672148002030505359311404736891180931646889) (610558547235588905052750521326620086755866569883603088940660295682786729) := rfl
  have hBridge3 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt4 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge8 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge10 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge9.trans hBridge8
  have hInt11 : (610558547235588905052750521326620086755866569883603088940660295682786729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32294175676594557594239864672148002030505359311404736891180931646889 : Int) * (31845010847164098657529 : Int) * (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 : Int) = (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281 : Int) * 610558547235588905052750521326620086755866569883603088940660295682786729 * 848351382222822250102009 := rfl
  have hBridge15 : (q11EdgeS001G004082E2LogP3 * (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281) (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281 : Int) * 517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 = (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281 : Int) * 517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 := rfl
  have hBridge19 : (q11EdgeS001G004082E2LogP3 * (q11EdgeS001G004082E2LogY ^ 2)) = q11EdgeS001G004082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 3 q11EdgeS001G004082E2LogP3 q11EdgeS001G004082E2LogP4 q11EdgeS001G004082E2LogP3_exact hBridge19
theorem q11EdgeS001G004082E2LogP5_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G004082E2LogP5 := by
  have hBridge1 : q11EdgeS001G004082E2LogP5 = N3.frac (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649) (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049) := rfl
  have hBridge2 : q11EdgeS001G004082E2LogP4 = N3.frac (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281) (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561) := rfl
  have hBridge3 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt4 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge8 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge10 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge9.trans hBridge8
  have hInt11 : (517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1028408374721376681484269567372007657146735313013321792675279124117760030647680995969277281 : Int) * (31845010847164098657529 : Int) * (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 : Int) = (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649 : Int) * 517968187475270156499415354412504052454495801724498837873403949146985266227861119328225641438561 * 848351382222822250102009 := rfl
  have hBridge15 : (q11EdgeS001G004082E2LogP4 * (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649) (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649 : Int) * 439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 = (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649 : Int) * 439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 := rfl
  have hBridge19 : (q11EdgeS001G004082E2LogP4 * (q11EdgeS001G004082E2LogY ^ 2)) = q11EdgeS001G004082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 4 q11EdgeS001G004082E2LogP4 q11EdgeS001G004082E2LogP5 q11EdgeS001G004082E2LogP4_exact hBridge19
theorem q11EdgeS001G004082E2LogP6_exact : (q11EdgeS001G004082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G004082E2LogP6 := by
  have hBridge1 : q11EdgeS001G004082E2LogP6 = N3.frac (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321) (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441) := rfl
  have hBridge2 : q11EdgeS001G004082E2LogP5 = N3.frac (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649) (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049) := rfl
  have hBridge3 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hInt4 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge8 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge10 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge9.trans hBridge8
  have hInt11 : (439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32749675848316641458322787125683874793141739190618460510676332566153620451011537139573256640011271068940459298649 : Int) * (31845010847164098657529 : Int) * (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 : Int) = (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321 : Int) * 439419027792095365104134230573084297329462447496470475409933554718554156798488808672442981841111303295888368239756169049 * 848351382222822250102009 := rfl
  have hBridge15 : (q11EdgeS001G004082E2LogP5 * (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321) (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321 : Int) * 372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 = (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321 : Int) * 372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 := rfl
  have hBridge19 : (q11EdgeS001G004082E2LogP5 * (q11EdgeS001G004082E2LogY ^ 2)) = q11EdgeS001G004082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2LogY ^ 2) 5 q11EdgeS001G004082E2LogP5 q11EdgeS001G004082E2LogP6 q11EdgeS001G004082E2LogP5_exact hBridge19
def q11EdgeS001G004082E2LogPositive : QI := ⟨((-1955753161571 : Rat) / 1099511627776), ((-1955753159091 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082E2LogPositive_exact : logPos q11EdgeS001G004082E2LogArgument q11EdgeS001G004082E2LogK = q11EdgeS001G004082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G004082E2LogArgument q11EdgeS001G004082E2LogK q11EdgeS001G004082E2LogDown q11EdgeS001G004082E2LogUp q11EdgeS001G004082E2LogY q11EdgeS001G004082E2LogH0 q11EdgeS001G004082E2LogP6 q11EdgeS001G004082E2LogPositive
    q11EdgeS001G004082E2LogDown_exact q11EdgeS001G004082E2LogUp_exact q11EdgeS001G004082E2LogY_exact q11EdgeS001G004082E2LogH0_exact q11EdgeS001G004082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E2LogDown = N3.frac (371304109365) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G004082E2LogUp = N3.frac (742608218731) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G004082E2LogY = N3.frac (-178451704523) (921059923253) := rfl
  have hBridge7 : q11EdgeS001G004082E2LogH0 = N3.frac (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212) (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785) := rfl
  have hBridge8 : q11EdgeS001G004082E2LogP6 = N3.frac (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321) (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (371304109365 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 371304109364 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G004082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (921059923253 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921059923252 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-178451704523 : Int) * 1 < (0 : Int) * 921059923253 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178451704522 rfl
  have hBridge16 : q11EdgeS001G004082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G004082E2LogY) = N3.frac (178451704523) (921059923253) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178451704523) (921059923253))
  have hInt18 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-178451704523 : Int) * (1542079248822258924867016243973935888232599172104167902291208889227639558185257978694927065094097576465799054918213697219212 : Int) * (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) = (-275186670461879545405768439838278086440229340156627394676451543400921772122021922908595353779207487906805171563357720627134206582895876 : Int) * 921059923253 * 1522586931299610440085825108935737090246587380575270197295419767099790153306763722050014932079450665920253195950755125754785 := rfl
  have hBridge22 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0) = N3.frac (-275186670461879545405768439838278086440229340156627394676451543400921772122021922908595353779207487906805171563357720627134206582895876) (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-275186670461879545405768439838278086440229340156627394676451543400921772122021922908595353779207487906805171563357720627134206582895876 : Int) * (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) = (-550373340923759090811536879676556172880458680313254789352903086801843544244043845817190707558414975813610343126715441254268413165791752 : Int) * 1 * 1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) = N3.frac (-550373340923759090811536879676556172880458680313254789352903086801843544244043845817190707558414975813610343126715441254268413165791752) (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (343354320468336629869534753876591269680862329540920020351011977581954514712606082764965166520232805426468203583998197375496999178518200249791514647988461573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (178451704523 : Int) * (1042913782630751551772117729542495739251862934183287357578325706276388074276722385031047703406968397507242645972481463625043965783378321 : Int) * (343354320468336629869534753876591269680862329540920020351011977581954514712606082764965166520232805426468203583998197375496999178518200249791514647988461573 : Int) = (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * 921059923253 * 372781739602432848172158765493301245299169437947882737864165700869736563700820942296777652890177981661300851349374238253666061312647827298519441 := rfl
  have hBridge32 : ((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) = N3.frac (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883) (343354320468336629869534753876591269680862329540920020351011977581954514712606082764965166520232805426468203583998197375496999178518200249791514647988461573) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (921059923253 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-178451704523 : Int) * (-178451704523 : Int) * (848351382222822250102009 : Int) = (31845010847164098657529 : Int) * 921059923253 * 921059923253 := rfl
  have hBridge37 : (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) = N3.frac (31845010847164098657529) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G004082E2LogY ^ 2) = (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogY) := pow_two q11EdgeS001G004082E2LogY
  have hBridge39 : (q11EdgeS001G004082E2LogY ^ 2) = N3.frac (31845010847164098657529) (848351382222822250102009) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 848351382222822250102009 - (31845010847164098657529 : Int) * 1) * (848351382222822250102009 : Int) = (816506371375658151444480 : Int) * 1 * 848351382222822250102009 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2)) = N3.frac (816506371375658151444480) (848351382222822250102009) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (343354320468336629869534753876591269680862329540920020351011977581954514712606082764965166520232805426468203583998197375496999178518200249791514647988461573 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (848351382222822250102009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (330465649230381417396948520483887879253431907734154142733294155822521679300640195754131164198409900398078011133046303375178253382227552143745460088665538560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (816506371375658151444480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * 848351382222822250102009 * (330465649230381417396948520483887879253431907734154142733294155822521679300640195754131164198409900398078011133046303375178253382227552143745460088665538560 : Int) = (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * 343354320468336629869534753876591269680862329540920020351011977581954514712606082764965166520232805426468203583998197375496999178518200249791514647988461573 * (816506371375658151444480 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))) = N3.frac (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883) (330465649230381417396948520483887879253431907734154142733294155822521679300640195754131164198409900398078011133046303375178253382227552143745460088665538560) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (330465649230381417396948520483887879253431907734154142733294155822521679300640195754131164198409900398078011133046303375178253382227552143745460088665538560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * (165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 : Int) = (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * 1 * 330465649230381417396948520483887879253431907734154142733294155822521679300640195754131164198409900398078011133046303375178253382227552143745460088665538560 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2)))) = N3.frac (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883) (165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (-2 : Rat) = N3.frac (-2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-2 : Int)
  have hBridge61 : (q11EdgeS001G004082E2LogK : Rat) = (-2 : Rat) := by simp only [q11EdgeS001G004082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge62 : (q11EdgeS001G004082E2LogK : Rat) = N3.frac (-2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (-2 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1 rfl
  have hBridge66 : (q11EdgeS001G004082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge62, hBridge1] using N3.lt hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((742608218731 : Int) * 549755813888 - (371304109365 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G004082E2LogUp - q11EdgeS001G004082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (742608218730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (371304109365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (742608218730 : Int) = (1 : Int) * 1099511627776 * (371304109365 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G004082E2LogUp - q11EdgeS001G004082E2LogDown) / q11EdgeS001G004082E2LogDown) = N3.frac (1) (742608218730) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1090536642460258677409930117596830001536325295522708671019870714214321541692112645988632841854752671313657436739052801138088236161350922074360018292596277248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-550373340923759090811536879676556172880458680313254789352903086801843544244043845817190707558414975813610343126715441254268413165791752 : Int) * 165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 - (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * 1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605) * (1090536642460258677409930117596830001536325295522708671019870714214321541692112645988632841854752671313657436739052801138088236161350922074360018292596277248 : Int) = (-427984134085044826749304873409121448834893203909506704658878594752894062816261314466823115814801477579282060352973066993610368431887600457515510773852839903 : Int) * 1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 * 165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) = N3.frac (-427984134085044826749304873409121448834893203909506704658878594752894062816261314466823115814801477579282060352973066993610368431887600457515510773852839903) (1090536642460258677409930117596830001536325295522708671019870714214321541692112645988632841854752671313657436739052801138088236161350922074360018292596277248) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (-2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (-346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G004082E2LogK : Rat) * L2.hi) = N3.frac (-346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1090536642460258677409930117596830001536325295522708671019870714214321541692112645988632841854752671313657436739052801138088236161350922074360018292596277248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-427984134085044826749304873409121448834893203909506704658878594752894062816261314466823115814801477579282060352973066993610368431887600457515510773852839903 : Int) * 250000000000000000000 + (-346573590279972654709 : Int) * 1090536642460258677409930117596830001536325295522708671019870714214321541692112645988632841854752671313657436739052801138088236161350922074360018292596277248) * (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 : Int) = (-924963441907081466089202483753676017232189416785420013977598003137953758566251652214530493872284160281491969576623291417005078658928543851236010556216307880044291650949739 : Int) * 1090536642460258677409930117596830001536325295522708671019870714214321541692112645988632841854752671313657436739052801138088236161350922074360018292596277248 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogK : Rat) * L2.hi)) = N3.frac (-924963441907081466089202483753676017232189416785420013977598003137953758566251652214530493872284160281491969576623291417005078658928543851236010556216307880044291650949739) (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-550373340923759090811536879676556172880458680313254789352903086801843544244043845817190707558414975813610343126715441254268413165791752 : Int) * 165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 + (186109742180987125530261690102287077632959897408171791859368823765489291202510639990460362949498064891161274411545958135910918244859550363815845883 : Int) * 1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605) * (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 : Int) = (-2139920658141981149801374082048335697423518895772180294355054711046127945559013352968413339703623433229538018948221223806018605189317398126847229857418371237 : Int) * 1402393802088839975494247629569530368851507307597816670910657498853351852997132897997191377168602838050908151280730486495098635797515605 * 165232824615190708698474260241943939626715953867077071366647077911260839650320097877065582099204950199039005566523151687589126691113776071872730044332769280 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) = N3.frac (-2139920658141981149801374082048335697423518895772180294355054711046127945559013352968413339703623433229538018948221223806018605189317398126847229857418371237) (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (742608218730 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2139920658141981149801374082048335697423518895772180294355054711046127945559013352968413339703623433229538018948221223806018605189317398126847229857418371237 : Int) * 742608218730 + (1 : Int) * 5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240) * (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 : Int) = (-2139920658134638538886528015236815410941078782410143215843587879902429820155057782733163132765823947222934011003149760317591258349562282478792928110797840549 : Int) * 5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 * 742608218730 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogUp - q11EdgeS001G004082E2LogDown) / q11EdgeS001G004082E2LogDown)) = N3.frac (-2139920658134638538886528015236815410941078782410143215843587879902429820155057782733163132765823947222934011003149760317591258349562282478792928110797840549) (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (-2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (-693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G004082E2LogK : Rat) * L2.lo) = N3.frac (-693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2139920658134638538886528015236815410941078782410143215843587879902429820155057782733163132765823947222934011003149760317591258349562282478792928110797840549 : Int) * 500000000000000000000 + (-693147180559945309417 : Int) * 5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240) * (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 : Int) = (-924963440734959884547101413518099919743072124542095866994816750580459825781556265638536416025270251214971028874159845623510171453607589736306286042201122696829760688680341 : Int) * 5452683212301293387049650587984150007681626477613543355099353571071607708460563229943164209273763356568287183695264005690441180806754610371800091462981386240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogUp - q11EdgeS001G004082E2LogDown) / q11EdgeS001G004082E2LogDown)) + ((q11EdgeS001G004082E2LogK : Rat) * L2.lo)) = N3.frac (-924963440734959884547101413518099919743072124542095866994816750580459825781556265638536416025270251214971028874159845623510171453607589736306286042201122696829760688680341) (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-1955753161571 : Int) * 520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 ≤ (-924963441907081466089202483753676017232189416785420013977598003137953758566251652214530493872284160281491969576623291417005078658928543851236010556216307880044291650949739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 473799006964231613524680406926472097217428173212870299126754254339800363392016641797375482248980559447997366979767092700949283936437492821247278317229139887366055747649536 rfl
  have hInt115 : (-924963441907081466089202483753676017232189416785420013977598003137953758566251652214530493872284160281491969576623291417005078658928543851236010556216307880044291650949739 : Int) * 1099511627776 < ((-1955753161571 : Int)+1) * 520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 46209386542895517656049515175898165661144908529754303677368057354498162271412926487914683582944199135861808101034299443295976379148083271644423520594860112633944252350463 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogK : Rat) * L2.hi))) = N3.frac (-1955753161571) 1099511627776 := root129_rdn_cert (-1955753161571 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-1955753159091 : Int)-1) * 520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 < (-924963440734959884547101413518099919743072124542095866994816750580459825781556265638536416025270251214971028874159845623510171453607589736306286042201122696829760688680341 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134299575531137426325182250527610861081590051490973990933860627518112278238944521469379043550788207017458519216641340405462269027581142794805208729818870428543489759248383 rfl
  have hInt119 : (-924963440734959884547101413518099919743072124542095866994816750580459825781556265638536416025270251214971028874159845623510171453607589736306286042201122696829760688680341 : Int) * 1099511627776 ≤ (-1955753159091 : Int) * 520008393507127131180729922102370262878573081742624602804122311694298525663429568285290165831924758583859175080801392144245260315585576092891701837824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 385708817975989704855547671574759401796983030251650611870261684176186247424485046815911122281136551566400655864160051738782991288004433298086493108005129571456510240751616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogUp - q11EdgeS001G004082E2LogDown) / q11EdgeS001G004082E2LogDown)) + ((q11EdgeS001G004082E2LogK : Rat) * L2.lo))) = N3.frac (-1955753159091) 1099511627776 := root129_rup_cert (-1955753159091 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G004082E2LogPositive.lo = N3.frac (-1955753161571) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G004082E2LogPositive.hi = N3.frac (-1955753159091) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-1955753161571 : Int) * 1099511627776 = (-1955753161571 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogK : Rat) * L2.hi))) = q11EdgeS001G004082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-1955753159091 : Int) * 1099511627776 = (-1955753159091 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G004082E2LogY * q11EdgeS001G004082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS001G004082E2LogY) * q11EdgeS001G004082E2LogP6) / ((1 : Rat) - (q11EdgeS001G004082E2LogY ^ 2))))) + ((q11EdgeS001G004082E2LogUp - q11EdgeS001G004082E2LogDown) / q11EdgeS001G004082E2LogDown)) + ((q11EdgeS001G004082E2LogK : Rat) * L2.lo))) = q11EdgeS001G004082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge66), abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G004082E2LogValue : QI := ⟨((-1955753161571 : Rat) / 1099511627776), ((-1955753159091 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G004082E2LogValue_exact : logI q11EdgeS001G004082E2LogArgument = q11EdgeS001G004082E2LogValue := by
  refine q11LogI082_exact q11EdgeS001G004082E2LogArgument q11EdgeS001G004082E2LogK q11EdgeS001G004082E2LogPositive q11EdgeS001G004082E2LogValue q11EdgeS001G004082E2LogK_exact q11EdgeS001G004082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E2LogArgument = N3.frac (16527684686930739057434400105182133250321) (97884084959731480094819800169658025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97884084959731480094819800169658025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97884084959731480094819800169658024999999 rfl
  have hInt7 : (0 : Int) * 97884084959731480094819800169658025000000 < (16527684686930739057434400105182133250321 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16527684686930739057434400105182133250320 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G004082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082E2LogPositive.lo = N3.frac (-1955753161571) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G004082E2LogPositive.hi = N3.frac (-1955753159091) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G004082E2LogValue.lo = N3.frac (-1955753161571) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G004082E2LogValue.hi = N3.frac (-1955753159091) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-1955753161571 : Int) * 1099511627776 = (-1955753161571 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G004082E2LogPositive.lo = q11EdgeS001G004082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1955753159091 : Int) * 1099511627776 = (-1955753159091 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G004082E2LogPositive.hi = q11EdgeS001G004082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G004082E2AtanMagnitude : Rat := ((126216631470720960361 : Rat) / 24434537587500000000)
def q11EdgeS001G004082E2AtanReduced : Rat := ((24434537587500000000 : Rat) / 126216631470720960361)
def q11EdgeS001G004082E2AtanRatio : Rat := ((-28478481120720960361 : Rat) / 529301063470383841444)
def q11EdgeS001G004082E2AtanDown : Rat := ((-59158054451 : Rat) / 1099511627776)
def q11EdgeS001G004082E2AtanUp : Rat := ((-29579027225 : Rat) / 549755813888)
def q11EdgeS001G004082E2AtanIndex : Nat := 1
theorem q11EdgeS001G004082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G004082E2AtanArgument = q11EdgeS001G004082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS001G004082E2AtanArgument = N3.frac (126216631470720960361) (24434537587500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (0 : Int) * 24434537587500000000 ≤ (126216631470720960361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126216631470720960361 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G004082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G004082E2AtanMagnitude = N3.frac (126216631470720960361) (24434537587500000000) := rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126216631470720960361 : Int) * 24434537587500000000 = (126216631470720960361 : Int) * 24434537587500000000 := rfl
  have hBridge11 : q11EdgeS001G004082E2AtanArgument = q11EdgeS001G004082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G004082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS001G004082E2AtanMagnitude = q11EdgeS001G004082E2AtanReduced := by
  have hBridge1 : q11EdgeS001G004082E2AtanMagnitude = N3.frac (126216631470720960361) (24434537587500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt5 : (1 : Int) * 24434537587500000000 < (126216631470720960361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101782093883220960360 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24434537587500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24434537587500000000 * (126216631470720960361 : Int) = (24434537587500000000 : Int) * 1 * (126216631470720960361 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G004082E2AtanMagnitude) = N3.frac (24434537587500000000) (126216631470720960361) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G004082E2AtanReduced = N3.frac (24434537587500000000) (126216631470720960361) := rfl
  have hInt14 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24434537587500000000 : Int) * 126216631470720960361 = (24434537587500000000 : Int) * 126216631470720960361 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G004082E2AtanMagnitude) = q11EdgeS001G004082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G004082E2AtanIndex_exact : atIdx q11EdgeS001G004082E2AtanReduced = q11EdgeS001G004082E2AtanIndex := by
  have hBridge1 : q11EdgeS001G004082E2AtanReduced = N3.frac (24434537587500000000) (126216631470720960361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (126216631470720960361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126216631470720960360 rfl
  have hInt12 : (1 : Int) * 126216631470720960361 ≤ (24434537587500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69259669229279039639 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS001G004082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (126216631470720960361 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126216631470720960360 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (24434537587500000000 : Int) * 8 < (3 : Int) * 126216631470720960361 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183173593712162881082 rfl
  have hBridge25 : q11EdgeS001G004082E2AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS001G004082E2AtanIndex]
theorem q11EdgeS001G004082E2AtanRatio_exact : (q11EdgeS001G004082E2AtanReduced - (q11EdgeS001G004082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS001G004082E2AtanReduced * ((q11EdgeS001G004082E2AtanIndex : Rat) / 4)) = q11EdgeS001G004082E2AtanRatio := by
  have hBridge1 : q11EdgeS001G004082E2AtanReduced = N3.frac (24434537587500000000) (126216631470720960361) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS001G004082E2AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS001G004082E2AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS001G004082E2AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (504866525882883841444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24434537587500000000 : Int) * 4 - (1 : Int) * 126216631470720960361) * (504866525882883841444 : Int) = (-28478481120720960361 : Int) * 126216631470720960361 * 4 := rfl
  have hBridge16 : (q11EdgeS001G004082E2AtanReduced - ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-28478481120720960361) (504866525882883841444) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24434537587500000000 : Int) * (1 : Int) * (126216631470720960361 : Int) = (6108634396875000000 : Int) * 126216631470720960361 * 4 := rfl
  have hBridge22 : (q11EdgeS001G004082E2AtanReduced * ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (6108634396875000000) (126216631470720960361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 126216631470720960361 + (6108634396875000000 : Int) * 1) * (126216631470720960361 : Int) = (132325265867595960361 : Int) * 1 * 126216631470720960361 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G004082E2AtanReduced * ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (132325265867595960361) (126216631470720960361) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (504866525882883841444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (126216631470720960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (529301063470383841444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (132325265867595960361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-28478481120720960361 : Int) * 126216631470720960361 * (529301063470383841444 : Int) = (-28478481120720960361 : Int) * 504866525882883841444 * (132325265867595960361 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G004082E2AtanReduced - ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082E2AtanReduced * ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-28478481120720960361) (529301063470383841444) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G004082E2AtanRatio = N3.frac (-28478481120720960361) (529301063470383841444) := rfl
  have hInt35 : (529301063470383841444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (529301063470383841444 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-28478481120720960361 : Int) * 529301063470383841444 = (-28478481120720960361 : Int) * 529301063470383841444 := rfl
  have hBridge38 : ((q11EdgeS001G004082E2AtanReduced - ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G004082E2AtanReduced * ((q11EdgeS001G004082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G004082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G004082E2AtanDown_exact : rdn q11EdgeS001G004082E2AtanRatio = q11EdgeS001G004082E2AtanDown := by
  have hBridge1 : q11EdgeS001G004082E2AtanRatio = N3.frac (-28478481120720960361) (529301063470383841444) := rfl
  have hInt2 : 0 < (529301063470383841444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-59158054451 : Int) * 529301063470383841444 ≤ (-28478481120720960361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121186428809619880108 rfl
  have hInt4 : (-28478481120720960361 : Int) * 1099511627776 < ((-59158054451 : Int)+1) * 529301063470383841444 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 408114634660763961335 rfl
  have hBridge5 : (rdn q11EdgeS001G004082E2AtanRatio) = N3.frac (-59158054451) 1099511627776 := root129_rdn_cert (-59158054451 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59158054451 : Int) * 1099511627776 = (-59158054451 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G004082E2AtanRatio) = q11EdgeS001G004082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G004082E2AtanUp_exact : rup q11EdgeS001G004082E2AtanRatio = q11EdgeS001G004082E2AtanUp := by
  have hBridge1 : q11EdgeS001G004082E2AtanRatio = N3.frac (-28478481120720960361) (529301063470383841444) := rfl
  have hInt2 : 0 < (529301063470383841444 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-59158054450 : Int)-1) * 529301063470383841444 < (-28478481120720960361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121186428809619880107 rfl
  have hInt4 : (-28478481120720960361 : Int) * 1099511627776 ≤ (-59158054450 : Int) * 529301063470383841444 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 408114634660763961336 rfl
  have hBridge5 : (rup q11EdgeS001G004082E2AtanRatio) = N3.frac (-59158054450) 1099511627776 := root129_rup_cert (-59158054450 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G004082E2AtanUp = N3.frac (-29579027225) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-59158054450 : Int) * 549755813888 = (-29579027225 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G004082E2AtanRatio) = q11EdgeS001G004082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G004082E2AtanH0 : Rat := ((8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G004082E2AtanH1 : Rat := ((2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G004082E2AtanH2 : Rat := ((1221898886166827499520721452958013824420928235085572350115299033737254096093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G004082E2AtanH3 : Rat := ((144363658409769522445405926194181094836292373602735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G004082E2AtanH4 : Rat := ((13266686937103073593565327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G004082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G004082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G004082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G004082E2AtanP1 : Rat := ((3499675406427480911401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G004082E2AtanP2 : Rat := ((12247727950353353700511829337224229611782801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G004082E2AtanP3 : Rat := ((42863072292466090862108892063444629484911579923437210179936614201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G004082E2AtanP4 : Rat := ((150006839945866762488114181795967748447315150070365326815546795766466139649053599405601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G004082E2AtanP5 : Rat := ((524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G004082E2AtanP6 : Rat := ((1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G004082E2AtanH6_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 6 0 = q11EdgeS001G004082E2AtanH6 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G004082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G004082E2AtanH5_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 5 1 = q11EdgeS001G004082E2AtanH5 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3499675406427480911401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH6)) = q11EdgeS001G004082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E2AtanDown ^ 2) 5 0 q11EdgeS001G004082E2AtanH6 q11EdgeS001G004082E2AtanH5 q11EdgeS001G004082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_737c3754d0515104 : q11EdgeS001G004082E2AtanH4 = N3.frac (13266686937103073593565327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanH4_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 4 2 = q11EdgeS001G004082E2AtanH4 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH4 = N3.frac (13266686937103073593565327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_737c3754d0515104
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3499675406427480911401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3499675406427480911401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH5) = N3.frac (-3499675406427480911401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3499675406427480911401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13266686937103073593565327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH5)) = N3.frac (13266686937103073593565327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13266686937103073593565327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13266686937103073593565327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH5)) = q11EdgeS001G004082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E2AtanDown ^ 2) 4 1 q11EdgeS001G004082E2AtanH5 q11EdgeS001G004082E2AtanH4 q11EdgeS001G004082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_a40c8d5ee8962731 : q11EdgeS001G004082E2AtanH3 = N3.frac (144363658409769522445405926194181094836292373602735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanH3_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 3 3 = q11EdgeS001G004082E2AtanH3 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH3 = N3.frac (144363658409769522445405926194181094836292373602735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a40c8d5ee8962731
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E2AtanH4 = N3.frac (13266686937103073593565327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_737c3754d0515104
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3499675406427480911401 : Int) * (13266686937103073593565327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-46429097998552350965553177818703444234992593127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH4) = N3.frac (-46429097998552350965553177818703444234992593127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-46429097998552350965553177818703444234992593127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144363658409769522445405926194181094836292373602735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH4)) = N3.frac (144363658409769522445405926194181094836292373602735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144363658409769522445405926194181094836292373602735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144363658409769522445405926194181094836292373602735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH4)) = q11EdgeS001G004082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E2AtanDown ^ 2) 3 2 q11EdgeS001G004082E2AtanH4 q11EdgeS001G004082E2AtanH3 q11EdgeS001G004082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_387a6e59448103c5 : q11EdgeS001G004082E2AtanH2 = N3.frac (1221898886166827499520721452958013824420928235085572350115299033737254096093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanH2_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 2 4 = q11EdgeS001G004082E2AtanH2 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH2 = N3.frac (1221898886166827499520721452958013824420928235085572350115299033737254096093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_387a6e59448103c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E2AtanH3 = N3.frac (144363658409769522445405926194181094836292373602735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_a40c8d5ee8962731
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3499675406427480911401 : Int) * (144363658409769522445405926194181094836292373602735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-505225944918568176100743011365741409503621089846317572594812751706281735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH3) = N3.frac (-505225944918568176100743011365741409503621089846317572594812751706281735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-505225944918568176100743011365741409503621089846317572594812751706281735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221898886166827499520721452958013824420928235085572350115299033737254096093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH3)) = N3.frac (1221898886166827499520721452958013824420928235085572350115299033737254096093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221898886166827499520721452958013824420928235085572350115299033737254096093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221898886166827499520721452958013824420928235085572350115299033737254096093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH3)) = q11EdgeS001G004082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E2AtanDown ^ 2) 2 3 q11EdgeS001G004082E2AtanH3 q11EdgeS001G004082E2AtanH2 q11EdgeS001G004082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3d4ce35c99e1d57b : q11EdgeS001G004082E2AtanH1 = N3.frac (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanH1_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 1 5 = q11EdgeS001G004082E2AtanH1 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH1 = N3.frac (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d4ce35c99e1d57b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E2AtanH2 = N3.frac (1221898886166827499520721452958013824420928235085572350115299033737254096093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_387a6e59448103c5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3499675406427480911401 : Int) * (1221898886166827499520721452958013824420928235085572350115299033737254096093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4276249481059178262615607827121614829329469433070179852124928146158845924445088816922956073256293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH2) = N3.frac (-4276249481059178262615607827121614829329469433070179852124928146158845924445088816922956073256293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4276249481059178262615607827121614829329469433070179852124928146158845924445088816922956073256293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH2)) = N3.frac (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH2)) = q11EdgeS001G004082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E2AtanDown ^ 2) 1 4 q11EdgeS001G004082E2AtanH2 q11EdgeS001G004082E2AtanH1 q11EdgeS001G004082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2568da8ff0405713 : q11EdgeS001G004082E2AtanH0 = N3.frac (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanH0_exact : hsum (-q11EdgeS001G004082E2AtanDown ^ 2) 0 6 = q11EdgeS001G004082E2AtanH0 := by
  have hBridge1 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge8 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (-3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G004082E2AtanH0 = N3.frac (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2568da8ff0405713
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G004082E2AtanH1 = N3.frac (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3d4ce35c99e1d57b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3499675406427480911401 : Int) * (2462788777007591966903634462798711077536794253888863769436708128888504937352194746459598254338488987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8618961314119083072839175068978962974651823951050479976946333184994511164683530182038666201293135886794679596515961240787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH1) = N3.frac (-8618961314119083072839175068978962974651823951050479976946333184994511164683530182038666201293135886794679596515961240787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8618961314119083072839175068978962974651823951050479976946333184994511164683530182038666201293135886794679596515961240787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH1)) = N3.frac (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G004082E2AtanDown ^ 2)) * q11EdgeS001G004082E2AtanH1)) = q11EdgeS001G004082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G004082E2AtanDown ^ 2) 0 5 q11EdgeS001G004082E2AtanH1 q11EdgeS001G004082E2AtanH0 q11EdgeS001G004082E2AtanH1_exact hBridge33
theorem q11EdgeS001G004082E2AtanP0_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G004082E2AtanP0 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G004082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_be2a54e5832ddc7b : q11EdgeS001G004082E2AtanP1 = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanP1_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G004082E2AtanP1 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP1 = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be2a54e5832ddc7b
  have hBridge2 : q11EdgeS001G004082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge10 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3499675406427480911401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E2AtanP0 * (q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3499675406427480911401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3499675406427480911401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E2AtanP0 * (q11EdgeS001G004082E2AtanDown ^ 2)) = q11EdgeS001G004082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2AtanDown ^ 2) 0 q11EdgeS001G004082E2AtanP0 q11EdgeS001G004082E2AtanP1 q11EdgeS001G004082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8455320f21b9a6f3 : q11EdgeS001G004082E2AtanP2 = N3.frac (12247727950353353700511829337224229611782801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanP2_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G004082E2AtanP2 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP2 = N3.frac (12247727950353353700511829337224229611782801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8455320f21b9a6f3
  have hBridge2 : q11EdgeS001G004082E2AtanP1 = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_be2a54e5832ddc7b
  have hBridge3 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge10 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3499675406427480911401 : Int) * (3499675406427480911401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (12247727950353353700511829337224229611782801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E2AtanP1 * (q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (12247727950353353700511829337224229611782801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12247727950353353700511829337224229611782801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (12247727950353353700511829337224229611782801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E2AtanP1 * (q11EdgeS001G004082E2AtanDown ^ 2)) = q11EdgeS001G004082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2AtanDown ^ 2) 1 q11EdgeS001G004082E2AtanP1 q11EdgeS001G004082E2AtanP2 q11EdgeS001G004082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7e0de131a0014543 : q11EdgeS001G004082E2AtanP3 = N3.frac (42863072292466090862108892063444629484911579923437210179936614201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanP3_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G004082E2AtanP3 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP3 = N3.frac (42863072292466090862108892063444629484911579923437210179936614201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e0de131a0014543
  have hBridge2 : q11EdgeS001G004082E2AtanP2 = N3.frac (12247727950353353700511829337224229611782801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8455320f21b9a6f3
  have hBridge3 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge10 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12247727950353353700511829337224229611782801 : Int) * (3499675406427480911401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (42863072292466090862108892063444629484911579923437210179936614201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E2AtanP2 * (q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (42863072292466090862108892063444629484911579923437210179936614201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (42863072292466090862108892063444629484911579923437210179936614201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (42863072292466090862108892063444629484911579923437210179936614201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E2AtanP2 * (q11EdgeS001G004082E2AtanDown ^ 2)) = q11EdgeS001G004082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2AtanDown ^ 2) 2 q11EdgeS001G004082E2AtanP2 q11EdgeS001G004082E2AtanP3 q11EdgeS001G004082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ebb2efc0b4929594 : q11EdgeS001G004082E2AtanP4 = N3.frac (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanP4_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G004082E2AtanP4 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP4 = N3.frac (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebb2efc0b4929594
  have hBridge2 : q11EdgeS001G004082E2AtanP3 = N3.frac (42863072292466090862108892063444629484911579923437210179936614201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_7e0de131a0014543
  have hBridge3 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge10 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (42863072292466090862108892063444629484911579923437210179936614201 : Int) * (3499675406427480911401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E2AtanP3 * (q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E2AtanP3 * (q11EdgeS001G004082E2AtanDown ^ 2)) = q11EdgeS001G004082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2AtanDown ^ 2) 3 q11EdgeS001G004082E2AtanP3 q11EdgeS001G004082E2AtanP4 q11EdgeS001G004082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_2e65b15e6051ba9e : q11EdgeS001G004082E2AtanP5 = N3.frac (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanP5_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G004082E2AtanP5 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP5 = N3.frac (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e65b15e6051ba9e
  have hBridge2 : q11EdgeS001G004082E2AtanP4 = N3.frac (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_ebb2efc0b4929594
  have hBridge3 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge10 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (150006839945866762488114181795967748447315150070365326815546795766466139649053599405601 : Int) * (3499675406427480911401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E2AtanP4 * (q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E2AtanP4 * (q11EdgeS001G004082E2AtanDown ^ 2)) = q11EdgeS001G004082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2AtanDown ^ 2) 4 q11EdgeS001G004082E2AtanP4 q11EdgeS001G004082E2AtanP5 q11EdgeS001G004082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_69b68045749f6d27 : q11EdgeS001G004082E2AtanP6 = N3.frac (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanP6_exact : (q11EdgeS001G004082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G004082E2AtanP6 := by
  have hBridge1 : q11EdgeS001G004082E2AtanP6 = N3.frac (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_69b68045749f6d27
  have hBridge2 : q11EdgeS001G004082E2AtanP5 = N3.frac (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2e65b15e6051ba9e
  have hBridge3 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-59158054451 : Int) * (-59158054451 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3499675406427480911401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G004082E2AtanDown ^ 2) = (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanDown) := pow_two q11EdgeS001G004082E2AtanDown
  have hBridge10 : (q11EdgeS001G004082E2AtanDown ^ 2) = N3.frac (3499675406427480911401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (524975248554453340688939626482493488074157213565516886675076278774145637731968506745741613310011867344157001 : Int) * (3499675406427480911401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G004082E2AtanP5 * (q11EdgeS001G004082E2AtanDown ^ 2)) = N3.frac (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G004082E2AtanP5 * (q11EdgeS001G004082E2AtanDown ^ 2)) = q11EdgeS001G004082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G004082E2AtanDown ^ 2) 5 q11EdgeS001G004082E2AtanP5 q11EdgeS001G004082E2AtanP6 q11EdgeS001G004082E2AtanP5_exact hBridge19
def q11EdgeS001G004082E2AtanSeries : QI := ⟨((-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779 : Rat) / (45045 * 2 ^ 520)), ((-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G004082E2AtanShifted : QI := ⟨((2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G004082E2AtanPositive : QI := ⟨((20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS001G004082E2AtanValue : QI := ⟨((1516853006077 : Rat) / 1099511627776), ((1516853006079 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_478dded1dcc4a13c : q11EdgeS001G004082E2AtanSeries.lo = N3.frac (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d7105861024a6a67 : q11EdgeS001G004082E2AtanSeries.hi = N3.frac (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanSeries_exact : atser q11EdgeS001G004082E2AtanRatio = q11EdgeS001G004082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G004082E2AtanRatio q11EdgeS001G004082E2AtanDown q11EdgeS001G004082E2AtanUp q11EdgeS001G004082E2AtanH0 q11EdgeS001G004082E2AtanP6 q11EdgeS001G004082E2AtanSeries
    q11EdgeS001G004082E2AtanDown_exact q11EdgeS001G004082E2AtanUp_exact q11EdgeS001G004082E2AtanH0_exact q11EdgeS001G004082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E2AtanDown = N3.frac (-59158054451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G004082E2AtanUp = N3.frac (-29579027225) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G004082E2AtanH0 = N3.frac (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2568da8ff0405713
  have hBridge7 : q11EdgeS001G004082E2AtanP6 = N3.frac (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_69b68045749f6d27
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-59158054451 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59158054450 rfl
  have hBridge11 : q11EdgeS001G004082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-59158054451 : Int) * (8938876866257019180084920755921457181577778748202208991981288337228349499123671209209682482914384450038609811289054103307053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-528806564384816985216415116882821644627043229277776897906110877826885950090016718177447409000670032466531768268580697143723620546342903 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanH0) = N3.frac (-528806564384816985216415116882821644627043229277776897906110877826885950090016718177447409000670032466531768268580697143723620546342903) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS001G004082E2AtanDown) = N3.frac (59158054451) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-59158054451) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (59158054451 : Int) * (1837242966349174305898645328874645818537283136545717267904399325541394957234323131277387291149309427145896779612823550119514868401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) = N3.frac (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) / (13 : Rat)) = N3.frac (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-528806564384816985216415116882821644627043229277776897906110877826885950090016718177447409000670032466531768268580697143723620546342903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanH0) - (((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) / (13 : Rat))) = N3.frac (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-528806564384816985216415116882821644627043229277776897906110877826885950090016718177447409000670032466531768268580697143723620546342903 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (108687719443001214267242190852703099886368060965375610185539409962825517934564904166236498554826237462144579209560962275825388142570457302851 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8310742820464643237840933136765612453386446796404994171402900610367434475333804643344342487849644062295781269092936834971819668039607650667599729502988227917349 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanH0) + (((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) / (13 : Rat))) = N3.frac (-8310742820464643237840933136765612453386446796404994171402900610367434475333804643344342487849644062295781269092936834971819668039607650667599729502988227917349) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-29579027225 : Int) * 1099511627776 - (-59158054451 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS001G004082E2AtanUp - q11EdgeS001G004082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-8310742820464643237840933136765612453386446796404994171402900610367434475333804643344342487849644062295781269092936834971819668039607650667599729502988227917349 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanH0) + (((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G004082E2AtanUp - q11EdgeS001G004082E2AtanDown)) = N3.frac (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS001G004082E2AtanSeries.lo = N3.frac (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_478dded1dcc4a13c
  have hBridge53 : q11EdgeS001G004082E2AtanSeries.hi = N3.frac (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7105861024a6a67
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanH0) - (((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) / (13 : Rat))) = q11EdgeS001G004082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS001G004082E2AtanDown * q11EdgeS001G004082E2AtanH0) + (((-q11EdgeS001G004082E2AtanDown) * q11EdgeS001G004082E2AtanP6) / (13 : Rat))) + (q11EdgeS001G004082E2AtanUp - q11EdgeS001G004082E2AtanDown)) = q11EdgeS001G004082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b55061591da903c7 : q11EdgeS001G004082E2AtanShifted.lo = N3.frac (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_18235e7a2a88bc36 : q11EdgeS001G004082E2AtanShifted.hi = N3.frac (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanShifted_exact : atanS q11EdgeS001G004082E2AtanReduced = q11EdgeS001G004082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G004082E2AtanReduced q11EdgeS001G004082E2AtanRatio q11EdgeS001G004082E2AtanIndex q11EdgeS001G004082E2AtanSeries q11EdgeS001G004082E2AtanShifted
    q11EdgeS001G004082E2AtanIndex_exact q11EdgeS001G004082E2AtanRatio_exact q11EdgeS001G004082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS001G004082E2AtanSeries.lo = N3.frac (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_478dded1dcc4a13c
  have hBridge9 : q11EdgeS001G004082E2AtanSeries.hi = N3.frac (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d7105861024a6a67
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8310742820464643991046828876764027325374829405637476383933563100420413061121915685725181774384429934314716254038762447633753590297076222137539557516257336674779 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS001G004082E2AtanSeries.lo) = N3.frac (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-8310742820324024074391949266703028406170413620162548568066556984876983750087479773369206145491324873883286273252042430859455906711282196603126188691366386939429 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS001G004082E2AtanSeries.hi) = N3.frac (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS001G004082E2AtanShifted.lo = N3.frac (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b55061591da903c7
  have hBridge21 : q11EdgeS001G004082E2AtanShifted.hi = N3.frac (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18235e7a2a88bc36
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS001G004082E2AtanSeries.lo) = q11EdgeS001G004082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS001G004082E2AtanSeries.hi) = q11EdgeS001G004082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS001G004082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_13d71fd54e59cac4 : q11EdgeS001G004082E2AtanPositive.lo = N3.frac (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6cef7a31b2ee54d5 : q11EdgeS001G004082E2AtanPositive.hi = N3.frac (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G004082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G004082E2AtanPositive_exact : atanP q11EdgeS001G004082E2AtanMagnitude = q11EdgeS001G004082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G004082E2AtanMagnitude q11EdgeS001G004082E2AtanReduced q11EdgeS001G004082E2AtanShifted q11EdgeS001G004082E2AtanPositive
    q11EdgeS001G004082E2AtanReduced_exact q11EdgeS001G004082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E2AtanMagnitude = N3.frac (126216631470720960361) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (1 : Int) * 24434537587500000000 < (126216631470720960361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101782093883220960360 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G004082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G004082E2AtanShifted.lo = N3.frac (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b55061591da903c7
  have hBridge24 : q11EdgeS001G004082E2AtanShifted.hi = N3.frac (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18235e7a2a88bc36
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2819633248612433592380224314193064290611174588544613060412277230346351431822826875845722983025047973695974597428305779124141677428997136210182882724149593042448820000506754283 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082E2AtanShifted.hi) = N3.frac (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2819633248599023032061839722073696478090596632633973376370404459213082646040908396033578854074046570144940558903648030214835151632829449672946141775058808401575159235395472149 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082E2AtanShifted.lo) = N3.frac (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G004082E2AtanPositive.lo = N3.frac (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13d71fd54e59cac4
  have hBridge46 : q11EdgeS001G004082E2AtanPositive.hi = N3.frac (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cef7a31b2ee54d5
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G004082E2AtanShifted.hi) = q11EdgeS001G004082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G004082E2AtanShifted.lo) = q11EdgeS001G004082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G004082E2AtanValue_exact : atanI q11EdgeS001G004082E2AtanArgument = q11EdgeS001G004082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G004082E2AtanArgument q11EdgeS001G004082E2AtanMagnitude q11EdgeS001G004082E2AtanPositive q11EdgeS001G004082E2AtanValue
    q11EdgeS001G004082E2AtanMagnitude_exact q11EdgeS001G004082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E2AtanArgument = N3.frac (126216631470720960361) (24434537587500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24434537587500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24434537587499999999 rfl
  have hInt7 : (0 : Int) * 24434537587500000000 ≤ (126216631470720960361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126216631470720960361 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G004082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G004082E2AtanPositive.lo = N3.frac (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_13d71fd54e59cac4
  have hBridge10 : q11EdgeS001G004082E2AtanPositive.hi = N3.frac (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6cef7a31b2ee54d5
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1516853006077 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2877511411246455579265025242288523738088215492625565883713846520214287028540330538944571122106448119470668250634539131311620642515013452650430295321901072072957197164899991552 rfl
  have hInt13 : (20341739729848063337592744313672334166318258225387313497475505096326265722361874776762882964674839377790702228569547315286087538030734959196920889254465351101036099731639257877 : Int) * 1099511627776 < ((1516853006077 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11867476582021715474209387747071396643071648603775419460513639447374747657364525993527119008775587156415500818018055208549398489595927300358288057204443119927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS001G004082E2AtanPositive.lo) = N3.frac (1516853006077) 1099511627776 := root129_rdn_cert (1516853006077 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1516853006079 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2877590504094988975833849918969947988024571927640644749282561330642898936341549450648950002290990312033939662672726532729048405943329115437652002280170637213317128443444330495 rfl
  have hInt17 : (20341739729861473897984853845758042834106208246244752783423177187941539434864930686412972267055365064004094717748615240574824909170165617433462725864110839506953352259382260971 : Int) * 1099511627776 ≤ (1516853006079 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 11867397489173182077640563070389972393135292168760340594944924636946135749563307081822740128591044963852229405979867807131970726167611637571066350246173554786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS001G004082E2AtanPositive.hi) = N3.frac (1516853006079) 1099511627776 := root129_rup_cert (1516853006079 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G004082E2AtanValue.lo = N3.frac (1516853006077) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G004082E2AtanValue.hi = N3.frac (1516853006079) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1516853006077 : Int) * 1099511627776 = (1516853006077 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G004082E2AtanPositive.lo) = q11EdgeS001G004082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1516853006079 : Int) * 1099511627776 = (1516853006079 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G004082E2AtanPositive.hi) = q11EdgeS001G004082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G004082E2 : EV := ⟨⟨((-719600552677 : Rat) / 1099511627776), ((-719600552175 : Rat) / 1099511627776)⟩, ⟨((-1955753161571 : Rat) / 2199023255552), ((-1955753159091 : Rat) / 2199023255552)⟩, ⟨((1516853006077 : Rat) / 1099511627776), ((1516853006079 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G004082E2AtU_exact : edge q11EdgeS001G004082E2U q11EdgeS001G004082Y = q11EdgeS001G004082E2 := by
  refine q11Edge082_exact q11EdgeS001G004082E2U q11EdgeS001G004082Y q11EdgeS001G004082E2LogArgument q11EdgeS001G004082E2AtanArgument q11EdgeS001G004082E2LogValue q11EdgeS001G004082E2AtanValue q11EdgeS001G004082E2
    q11EdgeS001G004082E2LogArgument_exact q11EdgeS001G004082E2AtanArgument_exact q11EdgeS001G004082E2LogValue_exact q11EdgeS001G004082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G004082E2U = N3.frac (126216631470720960361) (312864323564914445000) := rfl
  have hBridge5 : q11EdgeS001G004082Y = N3.frac (4886907517500000) (62572864712982889) := rfl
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
  have hInt17 : 0 < (312864323564914445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312864323564914444999 rfl
  have hInt18 : (0 : Int) * 312864323564914445000 ≤ (126216631470720960361 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126216631470720960361 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G004082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62572864712982889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62572864712982888 rfl
  have hInt22 : (0 : Int) * 62572864712982889 ≤ (4886907517500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4886907517500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G004082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G004082E2LogValue.lo = N3.frac (-1955753161571) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G004082E2LogValue.hi = N3.frac (-1955753159091) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-1955753161571 : Int) * (2199023255552 : Int) = (-1955753161571 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) = N3.frac (-1955753161571) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1955753159091 : Int) * (2199023255552 : Int) = (-1955753159091 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) = N3.frac (-1955753159091) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G004082E2AtanValue.lo = N3.frac (1516853006077) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G004082E2AtanValue.hi = N3.frac (1516853006079) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-1955753161571 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4154776417123 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) - (1 : Rat)) = N3.frac (-4154776417123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126216631470720960361 : Int) * (-4154776417123 : Int) * (687995923351792473248251248640000 : Int) = (-524401883883256117766373284661403 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) - (1 : Rat))) = N3.frac (-524401883883256117766373284661403) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4886907517500000 : Int) * (1516853006077 : Int) * (2149987260474351478900785152 : Int) = (231647511198130140120234375 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.lo) = N3.frac (231647511198130140120234375) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-524401883883256117766373284661403 : Int) * 2149987260474351478900785152 + (231647511198130140120234375 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-450274680299854472927898284661403 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge57 : ((q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.lo)) = N3.frac (-450274680299854472927898284661403) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1955753159091 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4154776414643 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4154776414643) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312864323564914445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126216631470720960361 : Int) * (-4154776414643 : Int) * (687995923351792473248251248640000 : Int) = (-524401883570238871718985302966123 : Int) * 312864323564914445000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) - (1 : Rat))) = N3.frac (-524401883570238871718985302966123) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62572864712982889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4886907517500000 : Int) * (1516853006079 : Int) * (2149987260474351478900785152 : Int) = (231647511198435571840078125 : Int) * 62572864712982889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.hi) = N3.frac (231647511198435571840078125) (2149987260474351478900785152) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2149987260474351478900785152 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687995923351792473248251248640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-524401883570238871718985302966123 : Int) * 2149987260474351478900785152 + (231647511198435571840078125 : Int) * 687995923351792473248251248640000) * (687995923351792473248251248640000 : Int) = (-450274679986739488730160302966123 : Int) * 687995923351792473248251248640000 * 2149987260474351478900785152 := rfl
  have hBridge77 : ((q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.hi)) = N3.frac (-450274679986739488730160302966123) (687995923351792473248251248640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-719600552677 : Int) * 687995923351792473248251248640000 ≤ (-450274680299854472927898284661403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661802743182368294481919079350272 rfl
  have hInt80 : (-450274680299854472927898284661403 : Int) * 1099511627776 < ((-719600552677 : Int)+1) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26193180169424178766332169289727 rfl
  have hBridge81 : (rdn ((q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.lo))) = N3.frac (-719600552677) 1099511627776 := root129_rdn_cert (-719600552677 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687995923351792473248251248640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-719600552175 : Int)-1) * 687995923351792473248251248640000 < (-450274679986739488730160302966123 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 249411100245744908026248326807551 rfl
  have hInt84 : (-450274679986739488730160302966123 : Int) * 1099511627776 ≤ (-719600552175 : Int) * 687995923351792473248251248640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 438584823106047565222002921832448 rfl
  have hBridge85 : (rup ((q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.hi))) = N3.frac (-719600552175) 1099511627776 := root129_rup_cert (-719600552175 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G004082E2.g.lo = N3.frac (-719600552677) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-719600552677 : Int) * 1099511627776 = (-719600552677 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.lo))) = q11EdgeS001G004082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G004082E2.g.hi = N3.frac (-719600552175) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-719600552175 : Int) * 1099511627776 = (-719600552175 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G004082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS001G004082Y * q11EdgeS001G004082E2AtanValue.hi))) = q11EdgeS001G004082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G004082E2.l.lo = N3.frac (-1955753161571) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-1955753161571 : Int) * 2199023255552 = (-1955753161571 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.lo) = q11EdgeS001G004082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G004082E2.l.hi = N3.frac (-1955753159091) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1955753159091 : Int) * 2199023255552 = (-1955753159091 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G004082E2LogValue.hi) = q11EdgeS001G004082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G004082E2.a.lo = N3.frac (1516853006077) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1516853006077 : Int) * 1099511627776 = (1516853006077 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G004082E2AtanValue.lo = q11EdgeS001G004082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G004082E2.a.hi = N3.frac (1516853006079) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1516853006079 : Int) * 1099511627776 = (1516853006079 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G004082E2AtanValue.hi = q11EdgeS001G004082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G004082E2_exact : edge (q11EdgeS001G004082X - 2) q11EdgeS001G004082Y = q11EdgeS001G004082E2 := by
  rw [q11EdgeS001G004082E2U_exact]
  exact q11EdgeS001G004082E2AtU_exact

end Li2Lean.P0.Q11Data
end
