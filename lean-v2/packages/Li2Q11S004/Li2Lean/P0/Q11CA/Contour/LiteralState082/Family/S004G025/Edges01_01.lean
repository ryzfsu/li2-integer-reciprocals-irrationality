/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G025.Coordinates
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
def q11EdgeS004G025082P01U : Rat := ((4828963738122261879767 : Rat) / 2975126165037582102500)
def q11EdgeS004G025082P01LogArgument : Rat := ((29547913589283689771184690745336160363974289 : Rat) / 8851375697891230217968336239428320506250000)
def q11EdgeS004G025082P01AtanArgument : Rat := ((4828963738122261879767 : Rat) / 2495801034775000000000)
theorem q11EdgeS004G025082P01U_exact : q11EdgeS004G025082X - pinnedEdge 1 = q11EdgeS004G025082P01U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 32 - (12 : Int) * 5950252330075164205000) * (2975126165037582102500 : Int) = (4828963738122261879767 : Int) * 5950252330075164205000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G025082X - pinnedEdge 1) = N3.frac (4828963738122261879767) (2975126165037582102500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082P01U = N3.frac (4828963738122261879767) (2975126165037582102500) := rfl
  have hInt9 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4828963738122261879767 : Int) * 2975126165037582102500 = (4828963738122261879767 : Int) * 2975126165037582102500 := rfl
  have hBridge12 : (q11EdgeS004G025082X - pinnedEdge 1) = q11EdgeS004G025082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082P01LogArgument_exact : q11EdgeS004G025082P01U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082P01LogArgument := by
  have hBridge1 : q11EdgeS004G025082P01U = N3.frac (4828963738122261879767) (2975126165037582102500) := rfl
  have hInt2 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4828963738122261879767 : Int) * (4828963738122261879767 : Int) * (8851375697891230217968336239428320506250000 : Int) = (23318890784099729011884065745336160363974289 : Int) * 2975126165037582102500 * 2975126165037582102500 := rfl
  have hBridge6 : (q11EdgeS004G025082P01U * q11EdgeS004G025082P01U) = N3.frac (23318890784099729011884065745336160363974289) (8851375697891230217968336239428320506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01U ^ 2) = (q11EdgeS004G025082P01U * q11EdgeS004G025082P01U) := pow_two q11EdgeS004G025082P01U
  have hBridge8 : (q11EdgeS004G025082P01U ^ 2) = N3.frac (23318890784099729011884065745336160363974289) (8851375697891230217968336239428320506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23318890784099729011884065745336160363974289 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 8851375697891230217968336239428320506250000) * (8851375697891230217968336239428320506250000 : Int) = (29547913589283689771184690745336160363974289 : Int) * 8851375697891230217968336239428320506250000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082P01U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (29547913589283689771184690745336160363974289) (8851375697891230217968336239428320506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082P01LogArgument = N3.frac (29547913589283689771184690745336160363974289) (8851375697891230217968336239428320506250000) := rfl
  have hInt23 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (29547913589283689771184690745336160363974289 : Int) * 8851375697891230217968336239428320506250000 = (29547913589283689771184690745336160363974289 : Int) * 8851375697891230217968336239428320506250000 := rfl
  have hBridge26 : ((q11EdgeS004G025082P01U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082P01AtanArgument_exact : q11EdgeS004G025082P01U / q11EdgeS004G025082Y = q11EdgeS004G025082P01AtanArgument := by
  have hBridge1 : q11EdgeS004G025082P01U = N3.frac (4828963738122261879767) (2975126165037582102500) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4828963738122261879767 : Int) * 1190050466015032841 * (2495801034775000000000 : Int) = (4828963738122261879767 : Int) * 2975126165037582102500 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082P01U / q11EdgeS004G025082Y) = N3.frac (4828963738122261879767) (2495801034775000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082P01AtanArgument = N3.frac (4828963738122261879767) (2495801034775000000000) := rfl
  have hInt10 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4828963738122261879767 : Int) * 2495801034775000000000 = (4828963738122261879767 : Int) * 2495801034775000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082P01U / q11EdgeS004G025082Y) = q11EdgeS004G025082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082P01LogK : Int := 2
def q11EdgeS004G025082P01LogDown : Rat := ((458802615503 : Rat) / 549755813888)
def q11EdgeS004G025082P01LogUp : Rat := ((917605231007 : Rat) / 1099511627776)
def q11EdgeS004G025082P01LogY : Rat := ((-90953198385 : Rat) / 1008558429391)
theorem q11EdgeS004G025082P01LogK_exact : logRed q11EdgeS004G025082P01LogArgument = q11EdgeS004G025082P01LogK := by
  have hBridge1 : q11EdgeS004G025082P01LogArgument = N3.frac (29547913589283689771184690745336160363974289) (8851375697891230217968336239428320506250000) := rfl
  have hInt2 : (8851375697891230217968336239428320506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2098425613566310695782975339269928208972609 : Int) * 29547913589283689771184690745336160363974289 + (-7005023944240547744313380394708023194045805 : Int) * 8851375697891230217968336239428320506250000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082P01LogArgument.num = (29547913589283689771184690745336160363974289 : Int) ∧ q11EdgeS004G025082P01LogArgument.den = (8851375697891230217968336239428320506250000 : Nat) := N3.canonical hInt2 (2098425613566310695782975339269928208972609) (-7005023944240547744313380394708023194045805) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 29547913589283689771184690745336160363974289 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (29547913589283689771184690745336160363974289 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 29547913589283689771184690745336160363974289 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 8851375697891230217968336239428320506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (8851375697891230217968336239428320506250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 8851375697891230217968336239428320506250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (29547913589283689771184690745336160363974289 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (29547913589283689771184690745336160363974289 : Int) * 8851375697891230217968336239428320506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082P01LogArgument / pow2z (2 : Int)) = N3.frac (29547913589283689771184690745336160363974289) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (29547913589283689771184690745336160363974289 : Int) * 3 ≤ (4 : Int) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52978270398408614173939307594844647008077133 rfl
  have hBridge42 : (q11EdgeS004G025082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt45 : (2 : Int) * 35405502791564920871873344957713282025000000 ≤ (29547913589283689771184690745336160363974289 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 17832735184721227569807382320581917041922867 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G025082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 29547913589283689771184690745336160363974289 : Int) - (Nat.log2 8851375697891230217968336239428320506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G025082P01LogDown_exact : rdn (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK) = q11EdgeS004G025082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogArgument = N3.frac (29547913589283689771184690745336160363974289) (8851375697891230217968336239428320506250000) := rfl
  have hInt10 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29547913589283689771184690745336160363974289 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (29547913589283689771184690745336160363974289 : Int) * 8851375697891230217968336239428320506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK) = N3.frac (29547913589283689771184690745336160363974289) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35405502791564920871873344957713282025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (917605231006 : Int) * 35405502791564920871873344957713282025000000 ≤ (29547913589283689771184690745336160363974289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 393365281228673439302908042590659852251264 rfl
  have hInt18 : (29547913589283689771184690745336160363974289 : Int) * 1099511627776 < ((917605231006 : Int)+1) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35012137510336247432570436915122622172748735 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK)) = N3.frac (917605231006) 1099511627776 := root129_rdn_cert (917605231006 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P01LogDown = N3.frac (458802615503) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (917605231006 : Int) * 549755813888 = (458802615503 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK)) = q11EdgeS004G025082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P01LogUp_exact : rup (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK) = q11EdgeS004G025082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082P01LogK]
  have hBridge8 : pow2z q11EdgeS004G025082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogArgument = N3.frac (29547913589283689771184690745336160363974289) (8851375697891230217968336239428320506250000) := rfl
  have hInt10 : (8851375697891230217968336239428320506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29547913589283689771184690745336160363974289 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (29547913589283689771184690745336160363974289 : Int) * 8851375697891230217968336239428320506250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK) = N3.frac (29547913589283689771184690745336160363974289) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35405502791564920871873344957713282025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((917605231007 : Int)-1) * 35405502791564920871873344957713282025000000 < (29547913589283689771184690745336160363974289 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 393365281228673439302908042590659852251263 rfl
  have hInt18 : (29547913589283689771184690745336160363974289 : Int) * 1099511627776 ≤ (917605231007 : Int) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35012137510336247432570436915122622172748736 rfl
  have hBridge19 : (rup (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK)) = N3.frac (917605231007) 1099511627776 := root129_rup_cert (917605231007 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082P01LogUp = N3.frac (917605231007) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (917605231007 : Int) * 1099511627776 = (917605231007 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082P01LogArgument / pow2z q11EdgeS004G025082P01LogK)) = q11EdgeS004G025082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082P01LogY_exact : logCoordinate q11EdgeS004G025082P01LogDown = q11EdgeS004G025082P01LogY := by
  have hBridge1 : q11EdgeS004G025082P01LogDown = N3.frac (458802615503) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((458802615503 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-90953198385 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082P01LogDown - (1 : Rat)) = N3.frac (-90953198385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((458802615503 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1008558429391 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082P01LogDown + (1 : Rat)) = N3.frac (1008558429391) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-90953198385 : Int) * 549755813888 * (1008558429391 : Int) = (-90953198385 : Int) * 549755813888 * (1008558429391 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082P01LogDown - (1 : Rat)) / (q11EdgeS004G025082P01LogDown + (1 : Rat))) = N3.frac (-90953198385) (1008558429391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082P01LogDown = ((q11EdgeS004G025082P01LogDown - (1 : Rat)) / (q11EdgeS004G025082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082P01LogDown = N3.frac (-90953198385) (1008558429391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt23 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-90953198385 : Int) * 1008558429391 = (-90953198385 : Int) * 1008558429391 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082P01LogDown = q11EdgeS004G025082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082P01LogH0 : Rat := ((12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236 : Rat) / 11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411)
def q11EdgeS004G025082P01LogH1 : Rat := ((11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691 : Rat) / 35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393)
def q11EdgeS004G025082P01LogH2 : Rat := ((11644761022017138586295268711846267122911932641169094678763348397658633376 : Rat) / 57885404243659090790892571036640058174482577244760658337888189213624831255)
def q11EdgeS004G025082P01LogH3 : Rat := ((11453904196588449010478667662276076996744439742071 : Rat) / 79670029725303919669446546337307257857960202384397)
def q11EdgeS004G025082P01LogH4 : Rat := ((11263543519120198558413716 : Rat) / 100701820444068432530457219)
def q11EdgeS004G025082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P01LogP1 : Rat := ((8272484296461166608225 : Rat) / 1017190105495640732630881)
def q11EdgeS004G025082P01LogP2 : Rat := ((68433996435196602664974468509741750637650625 : Rat) / 1034675710718232722979825277107886465687794836161)
def q11EdgeS004G025082P01LogP3 : Rat := ((566119160854243351241854398249834426814372455159324069713801390625 : Rat) / 1052461895339256196198046746120728330445137768086557424325239803884087841)
def q11EdgeS004G025082P01LogP4 : Rat := ((4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625 : Rat) / 1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921)
def q11EdgeS004G025082P01LogP5 : Rat := ((38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625 : Rat) / 1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401)
def q11EdgeS004G025082P01LogP6 : Rat := ((320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625 : Rat) / 1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281)
theorem q11EdgeS004G025082P01LogH6_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 6 0 = q11EdgeS004G025082P01LogH6 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082P01LogH5_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 5 1 = q11EdgeS004G025082P01LogH5 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8272484296461166608225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1017190105495640732630881 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH6)) = q11EdgeS004G025082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 5 0 q11EdgeS004G025082P01LogH6 q11EdgeS004G025082P01LogH5 q11EdgeS004G025082P01LogH6_exact hBridge32
theorem q11EdgeS004G025082P01LogH4_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 4 2 = q11EdgeS004G025082P01LogH4 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH4 = N3.frac (11263543519120198558413716) (100701820444068432530457219) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11189091160452048058939691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8272484296461166608225 : Int) * (1 : Int) * (11189091160452048058939691 : Int) = (8272484296461166608225 : Int) * 1017190105495640732630881 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH5) = N3.frac (8272484296461166608225) (11189091160452048058939691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11189091160452048058939691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100701820444068432530457219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11189091160452048058939691 + (8272484296461166608225 : Int) * 9) * (100701820444068432530457219 : Int) = (11263543519120198558413716 : Int) * 9 * 11189091160452048058939691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH5)) = N3.frac (11263543519120198558413716) (100701820444068432530457219) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100701820444068432530457219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100701820444068432530457219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11263543519120198558413716 : Int) * 100701820444068432530457219 = (11263543519120198558413716 : Int) * 100701820444068432530457219 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH5)) = q11EdgeS004G025082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 4 1 q11EdgeS004G025082P01LogH5 q11EdgeS004G025082P01LogH4 q11EdgeS004G025082P01LogH5_exact hBridge32
theorem q11EdgeS004G025082P01LogH3_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 3 3 = q11EdgeS004G025082P01LogH3 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH3 = N3.frac (11453904196588449010478667662276076996744439742071) (79670029725303919669446546337307257857960202384397) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P01LogH4 = N3.frac (11263543519120198558413716) (100701820444068432530457219) := rfl
  have hInt19 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100701820444068432530457219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11381432817900559952778078048186751122565743197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8272484296461166608225 : Int) * (11263543519120198558413716 : Int) * (11381432817900559952778078048186751122565743197771 : Int) = (10353054098269865385798516298475124882670934900 : Int) * 1017190105495640732630881 * 100701820444068432530457219 := rfl
  have hBridge23 : ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH4) = N3.frac (10353054098269865385798516298475124882670934900) (11381432817900559952778078048186751122565743197771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11381432817900559952778078048186751122565743197771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (79670029725303919669446546337307257857960202384397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11381432817900559952778078048186751122565743197771 + (10353054098269865385798516298475124882670934900 : Int) * 7) * (79670029725303919669446546337307257857960202384397 : Int) = (11453904196588449010478667662276076996744439742071 : Int) * 7 * 11381432817900559952778078048186751122565743197771 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH4)) = N3.frac (11453904196588449010478667662276076996744439742071) (79670029725303919669446546337307257857960202384397) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79670029725303919669446546337307257857960202384397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (79670029725303919669446546337307257857960202384397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11453904196588449010478667662276076996744439742071 : Int) * 79670029725303919669446546337307257857960202384397 = (11453904196588449010478667662276076996744439742071 : Int) * 79670029725303919669446546337307257857960202384397 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH4)) = q11EdgeS004G025082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 3 2 q11EdgeS004G025082P01LogH4 q11EdgeS004G025082P01LogH3 q11EdgeS004G025082P01LogH4_exact hBridge32
theorem q11EdgeS004G025082P01LogH2_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 2 4 = q11EdgeS004G025082P01LogH2 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH2 = N3.frac (11644761022017138586295268711846267122911932641169094678763348397658633376) (57885404243659090790892571036640058174482577244760658337888189213624831255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P01LogH3 = N3.frac (11453904196588449010478667662276076996744439742071) (79670029725303919669446546337307257857960202384397) := rfl
  have hInt19 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79670029725303919669446546337307257857960202384397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11577080848731818158178514207328011634896515448952131667577637842724966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8272484296461166608225 : Int) * (11453904196588449010478667662276076996744439742071 : Int) * (11577080848731818158178514207328011634896515448952131667577637842724966251 : Int) = (13536034657064085623350900903651097603083438443392602237142110986733425 : Int) * 1017190105495640732630881 * 79670029725303919669446546337307257857960202384397 := rfl
  have hBridge23 : ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH3) = N3.frac (13536034657064085623350900903651097603083438443392602237142110986733425) (11577080848731818158178514207328011634896515448952131667577637842724966251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11577080848731818158178514207328011634896515448952131667577637842724966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57885404243659090790892571036640058174482577244760658337888189213624831255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11577080848731818158178514207328011634896515448952131667577637842724966251 + (13536034657064085623350900903651097603083438443392602237142110986733425 : Int) * 5) * (57885404243659090790892571036640058174482577244760658337888189213624831255 : Int) = (11644761022017138586295268711846267122911932641169094678763348397658633376 : Int) * 5 * 11577080848731818158178514207328011634896515448952131667577637842724966251 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH3)) = N3.frac (11644761022017138586295268711846267122911932641169094678763348397658633376) (57885404243659090790892571036640058174482577244760658337888189213624831255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57885404243659090790892571036640058174482577244760658337888189213624831255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57885404243659090790892571036640058174482577244760658337888189213624831255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11644761022017138586295268711846267122911932641169094678763348397658633376 : Int) * 57885404243659090790892571036640058174482577244760658337888189213624831255 = (11644761022017138586295268711846267122911932641169094678763348397658633376 : Int) * 57885404243659090790892571036640058174482577244760658337888189213624831255 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH3)) = q11EdgeS004G025082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 2 3 q11EdgeS004G025082P01LogH3 q11EdgeS004G025082P01LogH2 q11EdgeS004G025082P01LogH3_exact hBridge32
theorem q11EdgeS004G025082P01LogH1_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 1 5 = q11EdgeS004G025082P01LogH1 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH1 = N3.frac (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691) (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P01LogH2 = N3.frac (11644761022017138586295268711846267122911932641169094678763348397658633376) (57885404243659090790892571036640058174482577244760658337888189213624831255) := rfl
  have hInt19 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57885404243659090790892571036640058174482577244760658337888189213624831255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11776092089853080062750889441835240664183882886111669920520214268522312772748297242177105165397131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8272484296461166608225 : Int) * (11644761022017138586295268711846267122911932641169094678763348397658633376 : Int) * (11776092089853080062750889441835240664183882886111669920520214268522312772748297242177105165397131 : Int) = (19266220538135972828419515917501990896143434490356352794422916342341399417954736756279740223520 : Int) * 1017190105495640732630881 * 57885404243659090790892571036640058174482577244760658337888189213624831255 := rfl
  have hBridge23 : ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH2) = N3.frac (19266220538135972828419515917501990896143434490356352794422916342341399417954736756279740223520) (11776092089853080062750889441835240664183882886111669920520214268522312772748297242177105165397131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11776092089853080062750889441835240664183882886111669920520214268522312772748297242177105165397131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11776092089853080062750889441835240664183882886111669920520214268522312772748297242177105165397131 + (19266220538135972828419515917501990896143434490356352794422916342341399417954736756279740223520 : Int) * 3) * (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 : Int) = (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691 : Int) * 3 * 11776092089853080062750889441835240664183882886111669920520214268522312772748297242177105165397131 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH2)) = N3.frac (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691) (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691 : Int) * 35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 = (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691 : Int) * 35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH2)) = q11EdgeS004G025082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 1 4 q11EdgeS004G025082P01LogH2 q11EdgeS004G025082P01LogH1 q11EdgeS004G025082P01LogH2_exact hBridge32
theorem q11EdgeS004G025082P01LogH0_exact : hsum (q11EdgeS004G025082P01LogY ^ 2) 0 6 = q11EdgeS004G025082P01LogH0 := by
  have hBridge1 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt2 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge6 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge8 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082P01LogH0 = N3.frac (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236) (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082P01LogH1 = N3.frac (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691) (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393) := rfl
  have hInt19 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8272484296461166608225 : Int) * (11833890751467487981236147989587746636872313189582738978903483017549336971002161452445944386067691 : Int) * (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) = (32631891802517276179768078261688077459558453050187978130565313900095333863556567959976762566267556931053451001242452825 : Int) * 1017190105495640732630881 * 35328276269559240188252668325505721992551648658335009761560642805566938318244891726531315496191393 := rfl
  have hBridge23 : ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH1) = N3.frac (32631891802517276179768078261688077459558453050187978130565313900095333863556567959976762566267556931053451001242452825) (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 + (32631891802517276179768078261688077459558453050187978130565313900095333863556567959976762566267556931053451001242452825 : Int) * 1) * (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) = (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236 : Int) * 1 * 11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH1)) = N3.frac (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236) (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236 : Int) * 11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 = (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236 : Int) * 11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082P01LogY ^ 2) * q11EdgeS004G025082P01LogH1)) = q11EdgeS004G025082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 0 5 q11EdgeS004G025082P01LogH1 q11EdgeS004G025082P01LogH0 q11EdgeS004G025082P01LogH1_exact hBridge32
theorem q11EdgeS004G025082P01LogP0_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P01LogP0 := by
  have hBridge1 : q11EdgeS004G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082P01LogP1_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P01LogP1 := by
  have hBridge1 : q11EdgeS004G025082P01LogP1 = N3.frac (8272484296461166608225) (1017190105495640732630881) := rfl
  have hBridge2 : q11EdgeS004G025082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt4 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge8 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge10 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8272484296461166608225 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1 * 1017190105495640732630881 := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogP0 * (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8272484296461166608225 : Int) * 1017190105495640732630881 = (8272484296461166608225 : Int) * 1017190105495640732630881 := rfl
  have hBridge19 : (q11EdgeS004G025082P01LogP0 * (q11EdgeS004G025082P01LogY ^ 2)) = q11EdgeS004G025082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 0 q11EdgeS004G025082P01LogP0 q11EdgeS004G025082P01LogP1 q11EdgeS004G025082P01LogP0_exact hBridge19
theorem q11EdgeS004G025082P01LogP2_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P01LogP2 := by
  have hBridge1 : q11EdgeS004G025082P01LogP2 = N3.frac (68433996435196602664974468509741750637650625) (1034675710718232722979825277107886465687794836161) := rfl
  have hBridge2 : q11EdgeS004G025082P01LogP1 = N3.frac (8272484296461166608225) (1017190105495640732630881) := rfl
  have hBridge3 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt4 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge8 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge10 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge9.trans hBridge8
  have hInt11 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1034675710718232722979825277107886465687794836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8272484296461166608225 : Int) * (8272484296461166608225 : Int) * (1034675710718232722979825277107886465687794836161 : Int) = (68433996435196602664974468509741750637650625 : Int) * 1017190105495640732630881 * 1017190105495640732630881 := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogP1 * (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (68433996435196602664974468509741750637650625) (1034675710718232722979825277107886465687794836161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1034675710718232722979825277107886465687794836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1034675710718232722979825277107886465687794836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (68433996435196602664974468509741750637650625 : Int) * 1034675710718232722979825277107886465687794836161 = (68433996435196602664974468509741750637650625 : Int) * 1034675710718232722979825277107886465687794836161 := rfl
  have hBridge19 : (q11EdgeS004G025082P01LogP1 * (q11EdgeS004G025082P01LogY ^ 2)) = q11EdgeS004G025082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 1 q11EdgeS004G025082P01LogP1 q11EdgeS004G025082P01LogP2 q11EdgeS004G025082P01LogP1_exact hBridge19
theorem q11EdgeS004G025082P01LogP3_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P01LogP3 := by
  have hBridge1 : q11EdgeS004G025082P01LogP3 = N3.frac (566119160854243351241854398249834426814372455159324069713801390625) (1052461895339256196198046746120728330445137768086557424325239803884087841) := rfl
  have hBridge2 : q11EdgeS004G025082P01LogP2 = N3.frac (68433996435196602664974468509741750637650625) (1034675710718232722979825277107886465687794836161) := rfl
  have hBridge3 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt4 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge8 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge10 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge9.trans hBridge8
  have hInt11 : (1034675710718232722979825277107886465687794836161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1052461895339256196198046746120728330445137768086557424325239803884087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68433996435196602664974468509741750637650625 : Int) * (8272484296461166608225 : Int) * (1052461895339256196198046746120728330445137768086557424325239803884087841 : Int) = (566119160854243351241854398249834426814372455159324069713801390625 : Int) * 1034675710718232722979825277107886465687794836161 * 1017190105495640732630881 := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogP2 * (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (566119160854243351241854398249834426814372455159324069713801390625) (1052461895339256196198046746120728330445137768086557424325239803884087841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1052461895339256196198046746120728330445137768086557424325239803884087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1052461895339256196198046746120728330445137768086557424325239803884087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (566119160854243351241854398249834426814372455159324069713801390625 : Int) * 1052461895339256196198046746120728330445137768086557424325239803884087841 = (566119160854243351241854398249834426814372455159324069713801390625 : Int) * 1052461895339256196198046746120728330445137768086557424325239803884087841 := rfl
  have hBridge19 : (q11EdgeS004G025082P01LogP2 * (q11EdgeS004G025082P01LogY ^ 2)) = q11EdgeS004G025082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 2 q11EdgeS004G025082P01LogP2 q11EdgeS004G025082P01LogP3 q11EdgeS004G025082P01LogP2_exact hBridge19
theorem q11EdgeS004G025082P01LogP4_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P01LogP4 := by
  have hBridge1 : q11EdgeS004G025082P01LogP4 = N3.frac (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625) (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921) := rfl
  have hBridge2 : q11EdgeS004G025082P01LogP3 = N3.frac (566119160854243351241854398249834426814372455159324069713801390625) (1052461895339256196198046746120728330445137768086557424325239803884087841) := rfl
  have hBridge3 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt4 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge8 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge10 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge9.trans hBridge8
  have hInt11 : (1052461895339256196198046746120728330445137768086557424325239803884087841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (566119160854243351241854398249834426814372455159324069713801390625 : Int) * (8272484296461166608225 : Int) * (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 : Int) = (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625 : Int) * 1052461895339256196198046746120728330445137768086557424325239803884087841 * 1017190105495640732630881 := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogP3 * (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625) (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625 : Int) * 1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 = (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625 : Int) * 1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 := rfl
  have hBridge19 : (q11EdgeS004G025082P01LogP3 * (q11EdgeS004G025082P01LogY ^ 2)) = q11EdgeS004G025082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 3 q11EdgeS004G025082P01LogP3 q11EdgeS004G025082P01LogP4 q11EdgeS004G025082P01LogP3_exact hBridge19
theorem q11EdgeS004G025082P01LogP5_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P01LogP5 := by
  have hBridge1 : q11EdgeS004G025082P01LogP5 = N3.frac (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625) (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401) := rfl
  have hBridge2 : q11EdgeS004G025082P01LogP4 = N3.frac (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625) (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921) := rfl
  have hBridge3 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt4 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge8 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge10 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge9.trans hBridge8
  have hInt11 : (1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4683211868092501321372987207331248514922231961182293681509922601621791358785819562890625 : Int) * (8272484296461166608225 : Int) * (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 : Int) = (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625 : Int) * 1070553826350280005704626312894112787653080262373788174592746751683846615704390658379736833217921 * 1017190105495640732630881 := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogP4 * (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625) (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625 : Int) * 1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 = (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625 : Int) * 1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 := rfl
  have hBridge19 : (q11EdgeS004G025082P01LogP4 * (q11EdgeS004G025082P01LogY ^ 2)) = q11EdgeS004G025082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 4 q11EdgeS004G025082P01LogP4 q11EdgeS004G025082P01LogP5 q11EdgeS004G025082P01LogP4_exact hBridge19
theorem q11EdgeS004G025082P01LogP6_exact : (q11EdgeS004G025082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P01LogP6 := by
  have hBridge1 : q11EdgeS004G025082P01LogP6 = N3.frac (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625) (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281) := rfl
  have hBridge2 : q11EdgeS004G025082P01LogP5 = N3.frac (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625) (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401) := rfl
  have hBridge3 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hInt4 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge8 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge10 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge9.trans hBridge8
  have hInt11 : (1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (38741796635795781589224570766190560620308752291831060086735988528119512549816383366682150140170121607900390625 : Int) * (8272484296461166608225 : Int) * (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 : Int) = (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625 : Int) * 1088956759564003168595135177152621602142918869125305175446813758058431525102694415390807357548800930804464033035527218401 * 1017190105495640732630881 := rfl
  have hBridge15 : (q11EdgeS004G025082P01LogP5 * (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625) (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625 : Int) * 1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 = (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625 : Int) * 1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 := rfl
  have hBridge19 : (q11EdgeS004G025082P01LogP5 * (q11EdgeS004G025082P01LogY ^ 2)) = q11EdgeS004G025082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01LogY ^ 2) 5 q11EdgeS004G025082P01LogP5 q11EdgeS004G025082P01LogP6 q11EdgeS004G025082P01LogP5_exact hBridge19
def q11EdgeS004G025082P01LogPositive : QI := ⟨((165674445363 : Rat) / 137438953472), ((662697781453 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P01LogPositive_exact : logPos q11EdgeS004G025082P01LogArgument q11EdgeS004G025082P01LogK = q11EdgeS004G025082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082P01LogArgument q11EdgeS004G025082P01LogK q11EdgeS004G025082P01LogDown q11EdgeS004G025082P01LogUp q11EdgeS004G025082P01LogY q11EdgeS004G025082P01LogH0 q11EdgeS004G025082P01LogP6 q11EdgeS004G025082P01LogPositive
    q11EdgeS004G025082P01LogDown_exact q11EdgeS004G025082P01LogUp_exact q11EdgeS004G025082P01LogY_exact q11EdgeS004G025082P01LogH0_exact q11EdgeS004G025082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P01LogDown = N3.frac (458802615503) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082P01LogUp = N3.frac (917605231007) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082P01LogY = N3.frac (-90953198385) (1008558429391) := rfl
  have hBridge7 : q11EdgeS004G025082P01LogH0 = N3.frac (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236) (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411) := rfl
  have hBridge8 : q11EdgeS004G025082P01LogP6 = N3.frac (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625) (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (458802615503 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458802615502 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1008558429391 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1008558429390 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-90953198385 : Int) * 1 < (0 : Int) * 1008558429391 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 90953198384 rfl
  have hBridge16 : q11EdgeS004G025082P01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082P01LogY) = N3.frac (90953198385) (1008558429391) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-90953198385) (1008558429391))
  have hInt18 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-90953198385 : Int) * (12011156247006552130726255026940525701031666013428544908045516652542842109993195137258857695603077795780157814392041855236 : Int) * (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) = (-1092453076967218998340789527593425153682124318086428519043345458708550233141943068319122189086670676976181209539007391024503358993860 : Int) * 1008558429391 * 11978524355204034854546486948678837623572107560378356929914951338642746776129638569298880933036810238849104363390799402411 := rfl
  have hBridge22 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0) = N3.frac (-1092453076967218998340789527593425153682124318086428519043345458708550233141943068319122189086670676976181209539007391024503358993860) (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1092453076967218998340789527593425153682124318086428519043345458708550233141943068319122189086670676976181209539007391024503358993860 : Int) * (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) = (-2184906153934437996681579055186850307364248636172857038086690917417100466283886136638244378173341353952362419078014782049006717987720 : Int) * 1 * 12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) = N3.frac (-2184906153934437996681579055186850307364248636172857038086690917417100466283886136638244378173341353952362419078014782049006717987720) (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1117156008327307974222864446200804981138209378296682411692306335387770193742245395985828380281223059032639315659174602146416776154429897848708694448687689871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (90953198385 : Int) * (320490904286312657610978840699917695983015762350805492999261288351811032120086334724432839521820643421558714283979331508183837890625 : Int) * (1117156008327307974222864446200804981138209378296682411692306335387770193742245395985828380281223059032639315659174602146416776154429897848708694448687689871 : Int) = (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * 1008558429391 * 1107676041141099463397270914100378862358366391794402575461193164429389411657333078545726126264762141671731859836082382243923088264681956604041281 := rfl
  have hBridge32 : ((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) = N3.frac (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625) (1117156008327307974222864446200804981138209378296682411692306335387770193742245395985828380281223059032639315659174602146416776154429897848708694448687689871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1008558429391 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-90953198385 : Int) * (-90953198385 : Int) * (1017190105495640732630881 : Int) = (8272484296461166608225 : Int) * 1008558429391 * 1008558429391 := rfl
  have hBridge37 : (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) = N3.frac (8272484296461166608225) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082P01LogY ^ 2) = (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogY) := pow_two q11EdgeS004G025082P01LogY
  have hBridge39 : (q11EdgeS004G025082P01LogY ^ 2) = N3.frac (8272484296461166608225) (1017190105495640732630881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1017190105495640732630881 - (8272484296461166608225 : Int) * 1) * (1017190105495640732630881 : Int) = (1008917621199179566022656 : Int) * 1 * 1017190105495640732630881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2)) = N3.frac (1008917621199179566022656) (1017190105495640732630881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1117156008327307974222864446200804981138209378296682411692306335387770193742245395985828380281223059032639315659174602146416776154429897848708694448687689871 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1017190105495640732630881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1108070533069876361791833614586187459649653559935216567911998009196259322700112969486105164237552067596903013076099259225996901180673330059481028729971408896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1008917621199179566022656 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * 1017190105495640732630881 * (1108070533069876361791833614586187459649653559935216567911998009196259322700112969486105164237552067596903013076099259225996901180673330059481028729971408896 : Int) = (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * 1117156008327307974222864446200804981138209378296682411692306335387770193742245395985828380281223059032639315659174602146416776154429897848708694448687689871 * (1008917621199179566022656 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))) = N3.frac (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625) (1108070533069876361791833614586187459649653559935216567911998009196259322700112969486105164237552067596903013076099259225996901180673330059481028729971408896) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1108070533069876361791833614586187459649653559935216567911998009196259322700112969486105164237552067596903013076099259225996901180673330059481028729971408896 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * (554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 : Int) = (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * 1 * 1108070533069876361791833614586187459649653559935216567911998009196259322700112969486105164237552067596903013076099259225996901180673330059481028729971408896 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2)))) = N3.frac (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625) (554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G025082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082P01LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082P01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((917605231007 : Int) * 549755813888 - (458802615503 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G025082P01LogUp - q11EdgeS004G025082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (917605231006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (458802615503 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (917605231006 : Int) = (1 : Int) * 1099511627776 * (458802615503 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082P01LogUp - q11EdgeS004G025082P01LogDown) / q11EdgeS004G025082P01LogDown) = N3.frac (1) (917605231006) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2184906153934437996681579055186850307364248636172857038086690917417100466283886136638244378173341353952362419078014782049006717987720 : Int) * 554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 - (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * 12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701) * (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) = (-1102195159685811462963217762131380960449515017522067266588548710630689046708447588988144126663211618902315260970680023288953754719987749452496263217247939035 : Int) * 12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 * 554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) = N3.frac (-1102195159685811462963217762131380960449515017522067266588548710630689046708447588988144126663211618902315260970680023288953754719987749452496263217247939035) (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1102195159685811462963217762131380960449515017522067266588548710630689046708447588988144126663211618902315260970680023288953754719987749452496263217247939035 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928) * (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 : Int) = (3503046257382647220545070732967642020573093673024820167019994083188818949651594363933046269157273910912727876158566524093493600304182589759671984678903555013599788729751401 : Int) * 6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogK : Rat) * L2.lo)) = N3.frac (3503046257382647220545070732967642020573093673024820167019994083188818949651594363933046269157273910912727876158566524093493600304182589759671984678903555013599788729751401) (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2184906153934437996681579055186850307364248636172857038086690917417100466283886136638244378173341353952362419078014782049006717987720 : Int) * 554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 + (29149672798141041987827938652216926455915350223674825969309540617912958478449819545518854359637021517509374926196305365903525858716695556640625 : Int) * 12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701) * (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) = (-1102195159685170170161658659207648745799166245140037128883627864459364236814853503901618230633210204106403246497294817040577436001937871883604495915001845285 : Int) * 12081041710106422390247426012556208496109403680130912366944223985309721654187436965256575665877521978482160268188469564435579538661701 * 554035266534938180895916807293093729824826779967608283955999004598129661350056484743052582118776033798451506538049629612998450590336665029740514364985704448 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) = N3.frac (-1102195159685170170161658659207648745799166245140037128883627864459364236814853503901618230633210204106403246497294817040577436001937871883604495915001845285) (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (917605231006 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1102195159685170170161658659207648745799166245140037128883627864459364236814853503901618230633210204106403246497294817040577436001937871883604495915001845285 : Int) * 917605231006 + (1 : Int) * 6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928) * (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) = (-1102195159678528547243704227611402365757936344230911083181967152316686810450308986917861678541070878572464893852289748999451027561164472994982572919452341797 : Int) * 6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 * 917605231006 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogUp - q11EdgeS004G025082P01LogDown) / q11EdgeS004G025082P01LogDown)) = N3.frac (-1102195159678528547243704227611402365757936344230911083181967152316686810450308986917861678541070878572464893852289748999451027561164472994982572919452341797) (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1102195159678528547243704227611402365757936344230911083181967152316686810450308986917861678541070878572464893852289748999451027561164472994982572919452341797 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928) * (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 : Int) = (3503046257386119985386008495411063973140808766185260729012032689581340625956016065446070265830782546907733256753298497280496097167862651247346533882195926700847203946211479 : Int) * 6094387931884319989855084880224031028073094579643691123515989050579426274850621332173578403306536371782966571918545925742982956493703315327145658014842748928 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogUp - q11EdgeS004G025082P01LogDown) / q11EdgeS004G025082P01LogDown)) + ((q11EdgeS004G025082P01LogK : Rat) * L2.hi)) = N3.frac (3503046257386119985386008495411063973140808766185260729012032689581340625956016065446070265830782546907733256753298497280496097167862651247346533882195926700847203946211479) (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1325395562904 : Int) * 2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 ≤ (3503046257382647220545070732967642020573093673024820167019994083188818949651594363933046269157273910912727876158566524093493600304182589759671984678903555013599788729751401 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1339353475952046200182873401447922754221869018246095745604508284130217681886860300620546478958679305118925815585260289207227345929424964981996698668013523658662273326514176 rfl
  have hInt115 : (3503046257382647220545070732967642020573093673024820167019994083188818949651594363933046269157273910912727876158566524093493600304182589759671984678903555013599788729751401 : Int) * 1099511627776 < ((1325395562904 : Int)+1) * 2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1566677146475093077206216602626188720803829919953753918852807661771379472182382812026309067661945414397335557895796842437490326654013581831560763077650476341337726673485823 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogK : Rat) * L2.lo))) = N3.frac (1325395562904) 1099511627776 := root129_rdn_cert (1325395562904 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1325395562906 : Int)-1) * 2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 < (3503046257386119985386008495411063973140808766185260729012032689581340625956016065446070265830782546907733256753298497280496097167862651247346533882195926700847203946211479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2251668176667647829267853568714496225035656725208851348423259845067493664742233834612380512399886009194819251377704930323708853334798173607438769211370609157234023626440703 rfl
  have hInt119 : (3503046257386119985386008495411063973140808766185260729012032689581340625956016065446070265830782546907733256753298497280496097167862651247346533882195926700847203946211479 : Int) * 1099511627776 ≤ (1325395562906 : Int) * 2906030622427139277389090004074111475025698938199849664457315945901597154069243112646855546620624719516261373481057131644717672583438546813557461745664000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 654362445759491448121236435359615249990042212990998316034056100834103489327009278034475034220738710321442122103352201321008819248640373206118692534293390842765976373559296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogUp - q11EdgeS004G025082P01LogDown) / q11EdgeS004G025082P01LogDown)) + ((q11EdgeS004G025082P01LogK : Rat) * L2.hi))) = N3.frac (1325395562906) 1099511627776 := root129_rup_cert (1325395562906 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082P01LogPositive.lo = N3.frac (165674445363) (137438953472) := rfl
  have hBridge122 : q11EdgeS004G025082P01LogPositive.hi = N3.frac (662697781453) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1325395562904 : Int) * 137438953472 = (165674445363 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogK : Rat) * L2.lo))) = q11EdgeS004G025082P01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1325395562906 : Int) * 549755813888 = (662697781453 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082P01LogY * q11EdgeS004G025082P01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082P01LogY) * q11EdgeS004G025082P01LogP6) / ((1 : Rat) - (q11EdgeS004G025082P01LogY ^ 2))))) + ((q11EdgeS004G025082P01LogUp - q11EdgeS004G025082P01LogDown) / q11EdgeS004G025082P01LogDown)) + ((q11EdgeS004G025082P01LogK : Rat) * L2.hi))) = q11EdgeS004G025082P01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082P01LogValue : QI := ⟨((165674445363 : Rat) / 137438953472), ((662697781453 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082P01LogValue_exact : logI q11EdgeS004G025082P01LogArgument = q11EdgeS004G025082P01LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082P01LogArgument q11EdgeS004G025082P01LogK q11EdgeS004G025082P01LogPositive q11EdgeS004G025082P01LogValue q11EdgeS004G025082P01LogK_exact q11EdgeS004G025082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P01LogArgument = N3.frac (29547913589283689771184690745336160363974289) (8851375697891230217968336239428320506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (8851375697891230217968336239428320506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8851375697891230217968336239428320506249999 rfl
  have hInt7 : (0 : Int) * 8851375697891230217968336239428320506250000 < (29547913589283689771184690745336160363974289 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29547913589283689771184690745336160363974288 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P01LogPositive.lo = N3.frac (165674445363) (137438953472) := rfl
  have hBridge10 : q11EdgeS004G025082P01LogPositive.hi = N3.frac (662697781453) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G025082P01LogValue.lo = N3.frac (165674445363) (137438953472) := rfl
  have hBridge12 : q11EdgeS004G025082P01LogValue.hi = N3.frac (662697781453) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (165674445363 : Int) * 137438953472 = (165674445363 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS004G025082P01LogPositive.lo = q11EdgeS004G025082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (662697781453 : Int) * 549755813888 = (662697781453 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G025082P01LogPositive.hi = q11EdgeS004G025082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082P01AtanMagnitude : Rat := ((4828963738122261879767 : Rat) / 2495801034775000000000)
def q11EdgeS004G025082P01AtanReduced : Rat := ((2495801034775000000000 : Rat) / 4828963738122261879767)
def q11EdgeS004G025082P01AtanRatio : Rat := ((162638331427738120233 : Rat) / 12153728511019523759534)
def q11EdgeS004G025082P01AtanDown : Rat := ((14713405549 : Rat) / 1099511627776)
def q11EdgeS004G025082P01AtanUp : Rat := ((7356702775 : Rat) / 549755813888)
def q11EdgeS004G025082P01AtanIndex : Nat := 2
theorem q11EdgeS004G025082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082P01AtanArgument = q11EdgeS004G025082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082P01AtanArgument = N3.frac (4828963738122261879767) (2495801034775000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt5 : (0 : Int) * 2495801034775000000000 ≤ (4828963738122261879767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4828963738122261879767 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082P01AtanMagnitude = N3.frac (4828963738122261879767) (2495801034775000000000) := rfl
  have hInt8 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4828963738122261879767 : Int) * 2495801034775000000000 = (4828963738122261879767 : Int) * 2495801034775000000000 := rfl
  have hBridge11 : q11EdgeS004G025082P01AtanArgument = q11EdgeS004G025082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082P01AtanMagnitude = q11EdgeS004G025082P01AtanReduced := by
  have hBridge1 : q11EdgeS004G025082P01AtanMagnitude = N3.frac (4828963738122261879767) (2495801034775000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt5 : (1 : Int) * 2495801034775000000000 < (4828963738122261879767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333162703347261879766 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2495801034775000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 2495801034775000000000 * (4828963738122261879767 : Int) = (2495801034775000000000 : Int) * 1 * (4828963738122261879767 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082P01AtanMagnitude) = N3.frac (2495801034775000000000) (4828963738122261879767) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082P01AtanReduced = N3.frac (2495801034775000000000) (4828963738122261879767) := rfl
  have hInt14 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2495801034775000000000 : Int) * 4828963738122261879767 = (2495801034775000000000 : Int) * 4828963738122261879767 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082P01AtanMagnitude) = q11EdgeS004G025082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082P01AtanIndex_exact : atIdx q11EdgeS004G025082P01AtanReduced = q11EdgeS004G025082P01AtanIndex := by
  have hBridge1 : q11EdgeS004G025082P01AtanReduced = N3.frac (2495801034775000000000) (4828963738122261879767) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (4828963738122261879767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4828963738122261879766 rfl
  have hInt12 : (1 : Int) * 4828963738122261879767 ≤ (2495801034775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15137444540077738120233 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (4828963738122261879767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4828963738122261879766 rfl
  have hInt24 : (3 : Int) * 4828963738122261879767 ≤ (2495801034775000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5479517063833214360699 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082P01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (4828963738122261879767 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4828963738122261879766 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (2495801034775000000000 : Int) * 8 < (5 : Int) * 4828963738122261879767 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4178410412411309398834 rfl
  have hBridge37 : q11EdgeS004G025082P01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G025082P01AtanIndex]
theorem q11EdgeS004G025082P01AtanRatio_exact : (q11EdgeS004G025082P01AtanReduced - (q11EdgeS004G025082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082P01AtanReduced * ((q11EdgeS004G025082P01AtanIndex : Rat) / 4)) = q11EdgeS004G025082P01AtanRatio := by
  have hBridge1 : q11EdgeS004G025082P01AtanReduced = N3.frac (2495801034775000000000) (4828963738122261879767) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G025082P01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082P01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082P01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9657927476244523759534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((2495801034775000000000 : Int) * 2 - (1 : Int) * 4828963738122261879767) * (9657927476244523759534 : Int) = (162638331427738120233 : Int) * 4828963738122261879767 * 2 := rfl
  have hBridge16 : (q11EdgeS004G025082P01AtanReduced - ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (162638331427738120233) (9657927476244523759534) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2495801034775000000000 : Int) * (1 : Int) * (4828963738122261879767 : Int) = (1247900517387500000000 : Int) * 4828963738122261879767 * 2 := rfl
  have hBridge22 : (q11EdgeS004G025082P01AtanReduced * ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1247900517387500000000) (4828963738122261879767) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 4828963738122261879767 + (1247900517387500000000 : Int) * 1) * (4828963738122261879767 : Int) = (6076864255509761879767 : Int) * 1 * 4828963738122261879767 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082P01AtanReduced * ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6076864255509761879767) (4828963738122261879767) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9657927476244523759534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4828963738122261879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12153728511019523759534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6076864255509761879767 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (162638331427738120233 : Int) * 4828963738122261879767 * (12153728511019523759534 : Int) = (162638331427738120233 : Int) * 9657927476244523759534 * (6076864255509761879767 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P01AtanReduced - ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P01AtanReduced * ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (162638331427738120233) (12153728511019523759534) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082P01AtanRatio = N3.frac (162638331427738120233) (12153728511019523759534) := rfl
  have hInt35 : (12153728511019523759534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12153728511019523759534 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (162638331427738120233 : Int) * 12153728511019523759534 = (162638331427738120233 : Int) * 12153728511019523759534 := rfl
  have hBridge38 : ((q11EdgeS004G025082P01AtanReduced - ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082P01AtanReduced * ((q11EdgeS004G025082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082P01AtanDown_exact : rdn q11EdgeS004G025082P01AtanRatio = q11EdgeS004G025082P01AtanDown := by
  have hBridge1 : q11EdgeS004G025082P01AtanRatio = N3.frac (162638331427738120233) (12153728511019523759534) := rfl
  have hInt2 : 0 < (12153728511019523759534 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (14713405549 : Int) * 12153728511019523759534 ≤ (162638331427738120233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11810750164367333137642 rfl
  have hInt4 : (162638331427738120233 : Int) * 1099511627776 < ((14713405549 : Int)+1) * 12153728511019523759534 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 342978346652190621891 rfl
  have hBridge5 : (rdn q11EdgeS004G025082P01AtanRatio) = N3.frac (14713405549) 1099511627776 := root129_rdn_cert (14713405549 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14713405549 : Int) * 1099511627776 = (14713405549 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082P01AtanRatio) = q11EdgeS004G025082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082P01AtanUp_exact : rup q11EdgeS004G025082P01AtanRatio = q11EdgeS004G025082P01AtanUp := by
  have hBridge1 : q11EdgeS004G025082P01AtanRatio = N3.frac (162638331427738120233) (12153728511019523759534) := rfl
  have hInt2 : 0 < (12153728511019523759534 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((14713405550 : Int)-1) * 12153728511019523759534 < (162638331427738120233 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11810750164367333137641 rfl
  have hInt4 : (162638331427738120233 : Int) * 1099511627776 ≤ (14713405550 : Int) * 12153728511019523759534 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 342978346652190621892 rfl
  have hBridge5 : (rup q11EdgeS004G025082P01AtanRatio) = N3.frac (14713405550) 1099511627776 := root129_rup_cert (14713405550 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082P01AtanUp = N3.frac (7356702775) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14713405550 : Int) * 549755813888 = (7356702775 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082P01AtanRatio) = q11EdgeS004G025082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082P01AtanH0 : Rat := ((8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G025082P01AtanH1 : Rat := ((2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G025082P01AtanH2 : Rat := ((1224268423580394247607311584404726911963659009408710952172418919862995496093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G025082P01AtanH3 : Rat := ((144668513111612251804068776652464450672007013522735 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G025082P01AtanH4 : Rat := ((13296235657035276825845327 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082P01AtanP1 : Rat := ((216484302849343991401 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082P01AtanP2 : Rat := ((46865453380166486994064189932981961942801 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082P01AtanP3 : Rat := ((10145635002723773813430155414271860482258500660536481797854201 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082P01AtanP4 : Rat := ((2196370720528558401317410977982455453236527561182414905626022217416173514395725601 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082P01AtanP5 : Rat := ((475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082P01AtanP6 : Rat := ((102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082P01AtanH6_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 6 0 = q11EdgeS004G025082P01AtanH6 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082P01AtanH5_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 5 1 = q11EdgeS004G025082P01AtanH5 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-216484302849343991401 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH6)) = q11EdgeS004G025082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P01AtanDown ^ 2) 5 0 q11EdgeS004G025082P01AtanH6 q11EdgeS004G025082P01AtanH5 q11EdgeS004G025082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_63ff7a05a76a8b38 : q11EdgeS004G025082P01AtanH4 = N3.frac (13296235657035276825845327) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanH4_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 4 2 = q11EdgeS004G025082P01AtanH4 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH4 = N3.frac (13296235657035276825845327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63ff7a05a76a8b38
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-216484302849343991401 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-216484302849343991401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH5) = N3.frac (-216484302849343991401) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-216484302849343991401 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13296235657035276825845327 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH5)) = N3.frac (13296235657035276825845327) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13296235657035276825845327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13296235657035276825845327 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH5)) = q11EdgeS004G025082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P01AtanDown ^ 2) 4 1 q11EdgeS004G025082P01AtanH5 q11EdgeS004G025082P01AtanH4 q11EdgeS004G025082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_676b806a44be454a : q11EdgeS004G025082P01AtanH3 = N3.frac (144668513111612251804068776652464450672007013522735) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanH3_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 3 3 = q11EdgeS004G025082P01AtanH3 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH3 = N3.frac (144668513111612251804068776652464450672007013522735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_676b806a44be454a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P01AtanH4 = N3.frac (13296235657035276825845327) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_63ff7a05a76a8b38
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-216484302849343991401 : Int) * (13296235657035276825845327 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-2878426306733871156574540921081181990044033127 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH4) = N3.frac (-2878426306733871156574540921081181990044033127) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-2878426306733871156574540921081181990044033127 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144668513111612251804068776652464450672007013522735 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH4)) = N3.frac (144668513111612251804068776652464450672007013522735) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144668513111612251804068776652464450672007013522735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144668513111612251804068776652464450672007013522735 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH4)) = q11EdgeS004G025082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P01AtanDown ^ 2) 3 2 q11EdgeS004G025082P01AtanH4 q11EdgeS004G025082P01AtanH3 q11EdgeS004G025082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3d6ead4b0ad7c1d6 : q11EdgeS004G025082P01AtanH2 = N3.frac (1224268423580394247607311584404726911963659009408710952172418919862995496093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanH2_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 2 4 = q11EdgeS004G025082P01AtanH2 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH2 = N3.frac (1224268423580394247607311584404726911963659009408710952172418919862995496093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d6ead4b0ad7c1d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P01AtanH3 = N3.frac (144668513111612251804068776652464450672007013522735) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_676b806a44be454a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-216484302849343991401 : Int) * (144668513111612251804068776652464450672007013522735 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-31318462205218558782716722023123900957466225218597161170835526558001735 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH3) = N3.frac (-31318462205218558782716722023123900957466225218597161170835526558001735) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-31318462205218558782716722023123900957466225218597161170835526558001735 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224268423580394247607311584404726911963659009408710952172418919862995496093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH3)) = N3.frac (1224268423580394247607311584404726911963659009408710952172418919862995496093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224268423580394247607311584404726911963659009408710952172418919862995496093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224268423580394247607311584404726911963659009408710952172418919862995496093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH3)) = q11EdgeS004G025082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P01AtanDown ^ 2) 2 3 q11EdgeS004G025082P01AtanH3 q11EdgeS004G025082P01AtanH2 q11EdgeS004G025082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_29c4022fccd5c0d6 : q11EdgeS004G025082P01AtanH1 = N3.frac (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanH1_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 1 5 = q11EdgeS004G025082P01AtanH1 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH1 = N3.frac (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29c4022fccd5c0d6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P01AtanH2 = N3.frac (1224268423580394247607311584404726911963659009408710952172418919862995496093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3d6ead4b0ad7c1d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216484302849343991401 : Int) * (1224268423580394247607311584404726911963659009408710952172418919862995496093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-265034896179267019008066215918345706206444230036471504912529866574560012942322586817714721096293 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH2) = N3.frac (-265034896179267019008066215918345706206444230036471504912529866574560012942322586817714721096293) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-265034896179267019008066215918345706206444230036471504912529866574560012942322586817714721096293 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH2)) = N3.frac (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH2)) = q11EdgeS004G025082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P01AtanDown ^ 2) 1 4 q11EdgeS004G025082P01AtanH2 q11EdgeS004G025082P01AtanH1 q11EdgeS004G025082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2cc2f639dd0606d9 : q11EdgeS004G025082P01AtanH0 = N3.frac (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanH0_exact : hsum (-q11EdgeS004G025082P01AtanDown ^ 2) 0 6 = q11EdgeS004G025082P01AtanH0 := by
  have hBridge1 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge8 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (-216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082P01AtanH0 = N3.frac (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cc2f639dd0606d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082P01AtanH1 = N3.frac (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_29c4022fccd5c0d6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-216484302849343991401 : Int) * (2466799991592471878147242004409914346659917279091897477783920527168089223263697512689703495690648987 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-534023476448663893842438045719186662021858518470615933898012430607135616935084678099049273224938768102820287770637360787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH1) = N3.frac (-534023476448663893842438045719186662021858518470615933898012430607135616935084678099049273224938768102820287770637360787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-534023476448663893842438045719186662021858518470615933898012430607135616935084678099049273224938768102820287770637360787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH1)) = N3.frac (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082P01AtanDown ^ 2)) * q11EdgeS004G025082P01AtanH1)) = q11EdgeS004G025082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082P01AtanDown ^ 2) 0 5 q11EdgeS004G025082P01AtanH1 q11EdgeS004G025082P01AtanH0 q11EdgeS004G025082P01AtanH1_exact hBridge33
theorem q11EdgeS004G025082P01AtanP0_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082P01AtanP0 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_ffce67169b32cabd : q11EdgeS004G025082P01AtanP1 = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanP1_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082P01AtanP1 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP1 = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffce67169b32cabd
  have hBridge2 : q11EdgeS004G025082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge10 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (216484302849343991401 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01AtanP0 * (q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216484302849343991401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (216484302849343991401 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P01AtanP0 * (q11EdgeS004G025082P01AtanDown ^ 2)) = q11EdgeS004G025082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01AtanDown ^ 2) 0 q11EdgeS004G025082P01AtanP0 q11EdgeS004G025082P01AtanP1 q11EdgeS004G025082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3e680ff3695b1244 : q11EdgeS004G025082P01AtanP2 = N3.frac (46865453380166486994064189932981961942801) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanP2_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082P01AtanP2 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP2 = N3.frac (46865453380166486994064189932981961942801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e680ff3695b1244
  have hBridge2 : q11EdgeS004G025082P01AtanP1 = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ffce67169b32cabd
  have hBridge3 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge10 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216484302849343991401 : Int) * (216484302849343991401 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (46865453380166486994064189932981961942801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01AtanP1 * (q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (46865453380166486994064189932981961942801) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (46865453380166486994064189932981961942801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (46865453380166486994064189932981961942801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P01AtanP1 * (q11EdgeS004G025082P01AtanDown ^ 2)) = q11EdgeS004G025082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01AtanDown ^ 2) 1 q11EdgeS004G025082P01AtanP1 q11EdgeS004G025082P01AtanP2 q11EdgeS004G025082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_0a13aebd6e97c26c : q11EdgeS004G025082P01AtanP3 = N3.frac (10145635002723773813430155414271860482258500660536481797854201) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanP3_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082P01AtanP3 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP3 = N3.frac (10145635002723773813430155414271860482258500660536481797854201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a13aebd6e97c26c
  have hBridge2 : q11EdgeS004G025082P01AtanP2 = N3.frac (46865453380166486994064189932981961942801) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3e680ff3695b1244
  have hBridge3 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge10 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46865453380166486994064189932981961942801 : Int) * (216484302849343991401 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (10145635002723773813430155414271860482258500660536481797854201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01AtanP2 * (q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (10145635002723773813430155414271860482258500660536481797854201) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10145635002723773813430155414271860482258500660536481797854201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (10145635002723773813430155414271860482258500660536481797854201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P01AtanP2 * (q11EdgeS004G025082P01AtanDown ^ 2)) = q11EdgeS004G025082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01AtanDown ^ 2) 2 q11EdgeS004G025082P01AtanP2 q11EdgeS004G025082P01AtanP3 q11EdgeS004G025082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cdf3a083db0e56db : q11EdgeS004G025082P01AtanP4 = N3.frac (2196370720528558401317410977982455453236527561182414905626022217416173514395725601) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanP4_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082P01AtanP4 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP4 = N3.frac (2196370720528558401317410977982455453236527561182414905626022217416173514395725601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdf3a083db0e56db
  have hBridge2 : q11EdgeS004G025082P01AtanP3 = N3.frac (10145635002723773813430155414271860482258500660536481797854201) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0a13aebd6e97c26c
  have hBridge3 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge10 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10145635002723773813430155414271860482258500660536481797854201 : Int) * (216484302849343991401 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2196370720528558401317410977982455453236527561182414905626022217416173514395725601 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01AtanP3 * (q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (2196370720528558401317410977982455453236527561182414905626022217416173514395725601) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2196370720528558401317410977982455453236527561182414905626022217416173514395725601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2196370720528558401317410977982455453236527561182414905626022217416173514395725601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P01AtanP3 * (q11EdgeS004G025082P01AtanDown ^ 2)) = q11EdgeS004G025082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01AtanDown ^ 2) 3 q11EdgeS004G025082P01AtanP3 q11EdgeS004G025082P01AtanP4 q11EdgeS004G025082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4470335c132bd8e0 : q11EdgeS004G025082P01AtanP5 = N3.frac (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanP5_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082P01AtanP5 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP5 = N3.frac (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4470335c132bd8e0
  have hBridge2 : q11EdgeS004G025082P01AtanP4 = N3.frac (2196370720528558401317410977982455453236527561182414905626022217416173514395725601) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cdf3a083db0e56db
  have hBridge3 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge10 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2196370720528558401317410977982455453236527561182414905626022217416173514395725601 : Int) * (216484302849343991401 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01AtanP4 * (q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P01AtanP4 * (q11EdgeS004G025082P01AtanDown ^ 2)) = q11EdgeS004G025082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01AtanDown ^ 2) 4 q11EdgeS004G025082P01AtanP4 q11EdgeS004G025082P01AtanP5 q11EdgeS004G025082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_422dca75a6e38f4b : q11EdgeS004G025082P01AtanP6 = N3.frac (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanP6_exact : (q11EdgeS004G025082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082P01AtanP6 := by
  have hBridge1 : q11EdgeS004G025082P01AtanP6 = N3.frac (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_422dca75a6e38f4b
  have hBridge2 : q11EdgeS004G025082P01AtanP5 = N3.frac (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4470335c132bd8e0
  have hBridge3 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (14713405549 : Int) * (14713405549 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (216484302849343991401 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082P01AtanDown ^ 2) = (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanDown) := pow_two q11EdgeS004G025082P01AtanDown
  have hBridge10 : (q11EdgeS004G025082P01AtanDown ^ 2) = N3.frac (216484302849343991401) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (475479784232336310945451676999130653795116954788928208062861799770275007525803038365262616566899557001 : Int) * (216484302849343991401 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082P01AtanP5 * (q11EdgeS004G025082P01AtanDown ^ 2)) = N3.frac (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082P01AtanP5 * (q11EdgeS004G025082P01AtanDown ^ 2)) = q11EdgeS004G025082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082P01AtanDown ^ 2) 5 q11EdgeS004G025082P01AtanP5 q11EdgeS004G025082P01AtanP6 q11EdgeS004G025082P01AtanP5_exact hBridge19
def q11EdgeS004G025082P01AtanSeries : QI := ⟨((2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651 : Rat) / (45045 * 2 ^ 520)), ((2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G025082P01AtanShifted : QI := ⟨((7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS004G025082P01AtanPositive : QI := ⟨((3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151 : Rat) / (859165191650390625 * 2 ^ 520)), ((16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G025082P01AtanValue : QI := ⟨((601305180749 : Rat) / 549755813888), ((300652590375 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_ce5894706bc34fb4 : q11EdgeS004G025082P01AtanSeries.lo = N3.frac (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_712d1cf8aaa6f28c : q11EdgeS004G025082P01AtanSeries.hi = N3.frac (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanSeries_exact : atser q11EdgeS004G025082P01AtanRatio = q11EdgeS004G025082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082P01AtanRatio q11EdgeS004G025082P01AtanDown q11EdgeS004G025082P01AtanUp q11EdgeS004G025082P01AtanH0 q11EdgeS004G025082P01AtanP6 q11EdgeS004G025082P01AtanSeries
    q11EdgeS004G025082P01AtanDown_exact q11EdgeS004G025082P01AtanUp_exact q11EdgeS004G025082P01AtanH0_exact q11EdgeS004G025082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P01AtanDown = N3.frac (14713405549) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082P01AtanUp = N3.frac (7356702775) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G025082P01AtanH0 = N3.frac (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2cc2f639dd0606d9
  have hBridge7 : q11EdgeS004G025082P01AtanP6 = N3.frac (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_422dca75a6e38f4b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (14713405549 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713405549 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082P01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (14713405549 : Int) * (8946961804094689599263917492944716957890408713634788856024336657982736874671419654713622099842452647157301670597799427187053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (131640277455057856871242309956170966838459138901072054313671837062607315877997383499371071409710974804453981476040632239163007071157097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanH0) = N3.frac (131640277455057856871242309956170966838459138901072054313671837062607315877997383499371071409710974804453981476040632239163007071157097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (14713405549 : Int) * (102933909608493829874659853439680025522850200467282003314636154564681376683804057517383964697104171803974195784688053348401 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) = N3.frac (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) / (13 : Rat)) = N3.frac (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((131640277455057856871242309956170966838459138901072054313671837062607315877997383499371071409710974804453981476040632239163007071157097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanH0) - ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) / (13 : Rat))) = N3.frac (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((131640277455057856871242309956170966838459138901072054313671837062607315877997383499371071409710974804453981476040632239163007071157097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1514508356813877534010082262086914824312365765851069420517403989488004647116441838304992390137992625651643272511241613370371303677149 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2068863294116489135209698364637364974474890773799273711766280722371974343979375847555336142685627049056155344753229534324374373801404240436347165989348299025221 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanH0) + ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) / (13 : Rat))) = N3.frac (2068863294116489135209698364637364974474890773799273711766280722371974343979375847555336142685627049056155344753229534324374373801404240436347165989348299025221) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7356702775 : Int) * 1099511627776 - (14713405549 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G025082P01AtanUp - q11EdgeS004G025082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((2068863294116489135209698364637364974474890773799273711766280722371974343979375847555336142685627049056155344753229534324374373801404240436347165989348299025221 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanH0) + ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P01AtanUp - q11EdgeS004G025082P01AtanDown)) = N3.frac (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082P01AtanSeries.lo = N3.frac (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce5894706bc34fb4
  have hBridge52 : q11EdgeS004G025082P01AtanSeries.hi = N3.frac (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712d1cf8aaa6f28c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanH0) - ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) / (13 : Rat))) = q11EdgeS004G025082P01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanH0) + ((q11EdgeS004G025082P01AtanDown * q11EdgeS004G025082P01AtanP6) / (13 : Rat))) + (q11EdgeS004G025082P01AtanUp - q11EdgeS004G025082P01AtanDown)) = q11EdgeS004G025082P01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b70eb85ad49c0d65 : q11EdgeS004G025082P01AtanShifted.lo = N3.frac (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f3aec1d2b8de0cd9 : q11EdgeS004G025082P01AtanShifted.hi = N3.frac (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanShifted_exact : atanS q11EdgeS004G025082P01AtanReduced = q11EdgeS004G025082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082P01AtanReduced q11EdgeS004G025082P01AtanRatio q11EdgeS004G025082P01AtanIndex q11EdgeS004G025082P01AtanSeries q11EdgeS004G025082P01AtanShifted
    q11EdgeS004G025082P01AtanIndex_exact q11EdgeS004G025082P01AtanRatio_exact q11EdgeS004G025082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082P01AtanSeries.lo = N3.frac (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ce5894706bc34fb4
  have hBridge9 : q11EdgeS004G025082P01AtanSeries.hi = N3.frac (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_712d1cf8aaa6f28c
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2068863294116489135209687869094452254303580083929197449446548237677216996068291661945688990813422532114215891155965878035478607913525737531966509316213816382651 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G025082P01AtanSeries.lo) = N3.frac (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (2068863294257108298658682234699949021690923950041719315102624347862425069225700717530472485043946237468650340594123938436738135129729694500820706800970140003141 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G025082P01AtanSeries.hi) = N3.frac (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082P01AtanShifted.lo = N3.frac (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b70eb85ad49c0d65
  have hBridge21 : q11EdgeS004G025082P01AtanShifted.hi = N3.frac (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3aec1d2b8de0cd9
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G025082P01AtanSeries.lo) = q11EdgeS004G025082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G025082P01AtanSeries.hi) = q11EdgeS004G025082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_a5a44662536fb3a4 : q11EdgeS004G025082P01AtanPositive.lo = N3.frac (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0e263026b511ccd8 : q11EdgeS004G025082P01AtanPositive.hi = N3.frac (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082P01AtanPositive_exact : atanP q11EdgeS004G025082P01AtanMagnitude = q11EdgeS004G025082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082P01AtanMagnitude q11EdgeS004G025082P01AtanReduced q11EdgeS004G025082P01AtanShifted q11EdgeS004G025082P01AtanPositive
    q11EdgeS004G025082P01AtanReduced_exact q11EdgeS004G025082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P01AtanMagnitude = N3.frac (4828963738122261879767) (2495801034775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt7 : (1 : Int) * 2495801034775000000000 < (4828963738122261879767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2333162703347261879766 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082P01AtanShifted.lo = N3.frac (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b70eb85ad49c0d65
  have hBridge24 : q11EdgeS004G025082P01AtanShifted.hi = N3.frac (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f3aec1d2b8de0cd9
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1406756121322648959694619156624352076437550164900844715290062840006595020591285902932697534690642566132403262027343358970278347486752106349682572112392849577271577061625095281 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P01AtanShifted.hi) = N3.frac (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (7033780606599834310000766951362709209483719478482587324581872907581814131387320946582176457997337680573862013362333662811774610645667099837517009668993214624986396875032725963 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P01AtanShifted.lo) = N3.frac (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082P01AtanPositive.lo = N3.frac (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5a44662536fb3a4
  have hBridge46 : q11EdgeS004G025082P01AtanPositive.hi = N3.frac (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e263026b511ccd8
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082P01AtanShifted.hi) = q11EdgeS004G025082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082P01AtanShifted.lo) = q11EdgeS004G025082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082P01AtanValue_exact : atanI q11EdgeS004G025082P01AtanArgument = q11EdgeS004G025082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082P01AtanArgument q11EdgeS004G025082P01AtanMagnitude q11EdgeS004G025082P01AtanPositive q11EdgeS004G025082P01AtanValue
    q11EdgeS004G025082P01AtanMagnitude_exact q11EdgeS004G025082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P01AtanArgument = N3.frac (4828963738122261879767) (2495801034775000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2495801034775000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2495801034774999999999 rfl
  have hInt7 : (0 : Int) * 2495801034775000000000 ≤ (4828963738122261879767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4828963738122261879767 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082P01AtanPositive.lo = N3.frac (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a5a44662536fb3a4
  have hBridge10 : q11EdgeS004G025082P01AtanPositive.hi = N3.frac (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0e263026b511ccd8
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1202610361498 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1933617212389500366723309552055081082091124440828405049539765119815335758867713143744341163866669545286276053825931320787589269116028204720967776436955328954081172486331826176 rfl
  have hInt13 : (3225518474369450426299974568948727614948336397885540596287493625327928410245654427589023654849334904164932103172227259911767495605194312731738182283330139251425406884804107151 : Int) * 1099511627776 < ((1202610361498 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1015380386264133843971573045816902994140848378451792019305732073702471178313258162749996862309737509890957759904587547184614557306159945880775894068313509445918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS004G025082P01AtanPositive.lo) = N3.frac (1202610361498) 1099511627776 := root129_rdn_cert (1202610361498 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1202610361500 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9668086159222316871152247517486972602359356247696649447904534357649276584104810345123220311914628274615700391760903226456490637722486014119180759482191188605000089241839992831 rfl
  have hInt17 : (16127592371860662620045926616469030102713085400396138835211708739572807949518518135864374663132073953575173263289929607977885450157327967268891857970176433283542114619745007157 : Int) * 1099511627776 ≤ (1202610361500 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5076901834045854182322165471872947778800507848704335896322951609939758101800046187348469818967407001270468676891691113404528494388454738889537593044153003394999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS004G025082P01AtanPositive.hi) = N3.frac (1202610361500) 1099511627776 := root129_rup_cert (1202610361500 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082P01AtanValue.lo = N3.frac (601305180749) (549755813888) := rfl
  have hBridge20 : q11EdgeS004G025082P01AtanValue.hi = N3.frac (300652590375) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1202610361498 : Int) * 549755813888 = (601305180749 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082P01AtanPositive.lo) = q11EdgeS004G025082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1202610361500 : Int) * 274877906944 = (300652590375 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082P01AtanPositive.hi) = q11EdgeS004G025082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082P01 : EV := ⟨⟨((74964716701 : Rat) / 274877906944), ((299858866809 : Rat) / 1099511627776)⟩, ⟨((165674445363 : Rat) / 274877906944), ((662697781453 : Rat) / 1099511627776)⟩, ⟨((601305180749 : Rat) / 549755813888), ((300652590375 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS004G025082P01AtU_exact : edge q11EdgeS004G025082P01U q11EdgeS004G025082Y = q11EdgeS004G025082P01 := by
  refine q11Edge082_exact q11EdgeS004G025082P01U q11EdgeS004G025082Y q11EdgeS004G025082P01LogArgument q11EdgeS004G025082P01AtanArgument q11EdgeS004G025082P01LogValue q11EdgeS004G025082P01AtanValue q11EdgeS004G025082P01
    q11EdgeS004G025082P01LogArgument_exact q11EdgeS004G025082P01AtanArgument_exact q11EdgeS004G025082P01LogValue_exact q11EdgeS004G025082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082P01U = N3.frac (4828963738122261879767) (2975126165037582102500) := rfl
  have hBridge5 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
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
  have hInt17 : 0 < (2975126165037582102500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2975126165037582102499 rfl
  have hInt18 : (0 : Int) * 2975126165037582102500 ≤ (4828963738122261879767 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4828963738122261879767 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082P01LogValue.lo = N3.frac (165674445363) (137438953472) := rfl
  have hBridge25 : q11EdgeS004G025082P01LogValue.hi = N3.frac (662697781453) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (165674445363 : Int) * (274877906944 : Int) = (165674445363 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) = N3.frac (165674445363) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (662697781453 : Int) * (1099511627776 : Int) = (662697781453 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) = N3.frac (662697781453) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082P01AtanValue.lo = N3.frac (601305180749) (549755813888) := rfl
  have hBridge37 : q11EdgeS004G025082P01AtanValue.hi = N3.frac (300652590375) (274877906944) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((165674445363 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-109203461581 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) - (1 : Rat)) = N3.frac (-109203461581) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4828963738122261879767 : Int) * (-109203461581 : Int) * (817796453139860079433754869760000 : Int) = (-527339556052076570267956425731627 : Int) * 2975126165037582102500 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) - (1 : Rat))) = N3.frac (-527339556052076570267956425731627) (817796453139860079433754869760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (601305180749 : Int) * (5111227832124125496460967936 : Int) = (4689806538527883154832734375 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.lo) = N3.frac (4689806538527883154832734375) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-527339556052076570267956425731627 : Int) * 5111227832124125496460967936 + (4689806538527883154832734375 : Int) * 817796453139860079433754869760000) * (817796453139860079433754869760000 : Int) = (223029490112384734505281074268373 : Int) * 817796453139860079433754869760000 * 5111227832124125496460967936 := rfl
  have hBridge57 : ((q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.lo)) = N3.frac (223029490112384734505281074268373) (817796453139860079433754869760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((662697781453 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-436813846323 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) - (1 : Rat)) = N3.frac (-436813846323) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2975126165037582102500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4828963738122261879767 : Int) * (-436813846323 : Int) * (3271185812559440317735019479040000 : Int) = (-2109358224203477317333703441046741 : Int) * 2975126165037582102500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) - (1 : Rat))) = N3.frac (-2109358224203477317333703441046741) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2555613916062062748230483968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (300652590375 : Int) * (2555613916062062748230483968 : Int) = (2344903269267841266533203125 : Int) * 1190050466015032841 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.hi) = N3.frac (2344903269267841266533203125) (2555613916062062748230483968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2555613916062062748230483968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2109358224203477317333703441046741 : Int) * 2555613916062062748230483968 + (2344903269267841266533203125 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (892117960459359503828796558953259 : Int) * 3271185812559440317735019479040000 * 2555613916062062748230483968 := rfl
  have hBridge77 : ((q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.hi)) = N3.frac (892117960459359503828796558953259) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (817796453139860079433754869760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (299858866804 : Int) * 817796453139860079433754869760000 ≤ (223029490112384734505281074268373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 670505470952026804274538058088448 rfl
  have hInt80 : (223029490112384734505281074268373 : Int) * 1099511627776 < ((299858866804 : Int)+1) * 817796453139860079433754869760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147290982187833275159216811671551 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.lo))) = N3.frac (299858866804) 1099511627776 := root129_rdn_cert (299858866804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((299858866809 : Int)-1) * 3271185812559440317735019479040000 < (892117960459359503828796558953259 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395104930445402755104442085801983 rfl
  have hInt84 : (892117960459359503828796558953259 : Int) * 1099511627776 ≤ (299858866809 : Int) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2876080882114037562630577393238016 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.hi))) = N3.frac (299858866809) 1099511627776 := root129_rup_cert (299858866809 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082P01.g.lo = N3.frac (74964716701) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (299858866804 : Int) * 274877906944 = (74964716701 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.lo))) = q11EdgeS004G025082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082P01.g.hi = N3.frac (299858866809) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (299858866809 : Int) * 1099511627776 = (299858866809 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082P01AtanValue.hi))) = q11EdgeS004G025082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082P01.l.lo = N3.frac (165674445363) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (165674445363 : Int) * 274877906944 = (165674445363 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.lo) = q11EdgeS004G025082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082P01.l.hi = N3.frac (662697781453) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (662697781453 : Int) * 1099511627776 = (662697781453 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082P01LogValue.hi) = q11EdgeS004G025082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082P01.a.lo = N3.frac (601305180749) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (601305180749 : Int) * 549755813888 = (601305180749 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS004G025082P01AtanValue.lo = q11EdgeS004G025082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082P01.a.hi = N3.frac (300652590375) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (300652590375 : Int) * 274877906944 = (300652590375 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS004G025082P01AtanValue.hi = q11EdgeS004G025082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082P01_exact : edge (q11EdgeS004G025082X - pinnedEdge 1) q11EdgeS004G025082Y = q11EdgeS004G025082P01 := by
  rw [q11EdgeS004G025082P01U_exact]
  exact q11EdgeS004G025082P01AtU_exact

end Li2Lean.P0.Q11Data
end
