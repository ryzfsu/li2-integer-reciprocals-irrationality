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
def q11EdgeS004G025082E0U : Rat := ((11889272100022710336409 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082E0LogArgument : Rat := ((166270882289114271775301291537179809951015281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082E0AtanArgument : Rat := ((11889272100022710336409 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082E0U_exact : q11EdgeS004G025082X = q11EdgeS004G025082E0U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082E0U = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11889272100022710336409 : Int) * 5950252330075164205000 = (11889272100022710336409 : Int) * 5950252330075164205000 := rfl
  have hBridge6 : q11EdgeS004G025082X = q11EdgeS004G025082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G025082E0LogArgument_exact : q11EdgeS004G025082E0U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082E0LogArgument := by
  have hBridge1 : q11EdgeS004G025082E0U = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (11889272100022710336409 : Int) * (11889272100022710336409 : Int) * (35405502791564920871873344957713282025000000 : Int) = (141354791068378428738098791537179809951015281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082E0U * q11EdgeS004G025082E0U) = N3.frac (141354791068378428738098791537179809951015281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0U ^ 2) = (q11EdgeS004G025082E0U * q11EdgeS004G025082E0U) := pow_two q11EdgeS004G025082E0U
  have hBridge8 : (q11EdgeS004G025082E0U ^ 2) = N3.frac (141354791068378428738098791537179809951015281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt10 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998320413910000000 : Int) * (998320413910000000 : Int) * (1416220111662596834874933798308531281 : Int) = (996643648829433721488100000000000000 : Int) * 1190050466015032841 * 1190050466015032841 := rfl
  have hBridge14 : (q11EdgeS004G025082Y * q11EdgeS004G025082Y) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G025082Y ^ 2) = (q11EdgeS004G025082Y * q11EdgeS004G025082Y) := pow_two q11EdgeS004G025082Y
  have hBridge16 : (q11EdgeS004G025082Y ^ 2) = N3.frac (996643648829433721488100000000000000) (1416220111662596834874933798308531281) := hBridge15.trans hBridge14
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1416220111662596834874933798308531281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((141354791068378428738098791537179809951015281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (166270882289114271775301291537179809951015281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082E0U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (166270882289114271775301291537179809951015281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082E0LogArgument = N3.frac (166270882289114271775301291537179809951015281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (166270882289114271775301291537179809951015281 : Int) * 35405502791564920871873344957713282025000000 = (166270882289114271775301291537179809951015281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082E0U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082E0AtanArgument_exact : q11EdgeS004G025082E0U / q11EdgeS004G025082Y = q11EdgeS004G025082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G025082E0U = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (11889272100022710336409 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (11889272100022710336409 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082E0U / q11EdgeS004G025082Y) = N3.frac (11889272100022710336409) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082E0AtanArgument = N3.frac (11889272100022710336409) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11889272100022710336409 : Int) * 4991602069550000000000 = (11889272100022710336409 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082E0U / q11EdgeS004G025082Y) = q11EdgeS004G025082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082E0LogK : Int := 2
def q11EdgeS004G025082E0LogDown : Rat := ((161359776397 : Rat) / 137438953472)
def q11EdgeS004G025082E0LogUp : Rat := ((1290878211177 : Rat) / 1099511627776)
def q11EdgeS004G025082E0LogY : Rat := ((23920822925 : Rat) / 298798729869)
theorem q11EdgeS004G025082E0LogK_exact : logRed q11EdgeS004G025082E0LogArgument = q11EdgeS004G025082E0LogK := by
  have hBridge1 : q11EdgeS004G025082E0LogArgument = N3.frac (166270882289114271775301291537179809951015281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (14141551312074585821959355102124438981271121 : Int) * 166270882289114271775301291537179809951015281 + (-66411377560089562362962055837448503672326715 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082E0LogArgument.num = (166270882289114271775301291537179809951015281 : Int) ∧ q11EdgeS004G025082E0LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (14141551312074585821959355102124438981271121) (-66411377560089562362962055837448503672326715) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 166270882289114271775301291537179809951015281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (166270882289114271775301291537179809951015281 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 166270882289114271775301291537179809951015281 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (166270882289114271775301291537179809951015281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (166270882289114271775301291537179809951015281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082E0LogArgument / pow2z (2 : Int)) = N3.frac (166270882289114271775301291537179809951015281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (141622011166259683487493379830853128100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141622011166259683487493379830853128099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (166270882289114271775301291537179809951015281 : Int) * 3 ≤ (4 : Int) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67675397797695918624069644711873082546954157 rfl
  have hBridge42 : (q11EdgeS004G025082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (141622011166259683487493379830853128100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 141622011166259683487493379830853128099999999 rfl
  have hInt45 : (2 : Int) * 141622011166259683487493379830853128100000000 ≤ (166270882289114271775301291537179809951015281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215568624534823448350917114949833173653045843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G025082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 166270882289114271775301291537179809951015281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G025082E0LogDown_exact : rdn (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK) = q11EdgeS004G025082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G025082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogArgument = N3.frac (166270882289114271775301291537179809951015281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166270882289114271775301291537179809951015281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (166270882289114271775301291537179809951015281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK) = N3.frac (166270882289114271775301291537179809951015281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141622011166259683487493379830853128100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1290878211176 : Int) * 141622011166259683487493379830853128100000000 ≤ (166270882289114271775301291537179809951015281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6924257910977046685702607931154790560045056 rfl
  have hInt18 : (166270882289114271775301291537179809951015281 : Int) * 1099511627776 < ((1290878211176 : Int)+1) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 134697753255282636801790771899698337539954943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK)) = N3.frac (1290878211176) 1099511627776 := root129_rdn_cert (1290878211176 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082E0LogDown = N3.frac (161359776397) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1290878211176 : Int) * 137438953472 = (161359776397 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK)) = q11EdgeS004G025082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082E0LogUp_exact : rup (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK) = q11EdgeS004G025082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G025082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G025082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogArgument = N3.frac (166270882289114271775301291537179809951015281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (141622011166259683487493379830853128100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (166270882289114271775301291537179809951015281 : Int) * 1 * (141622011166259683487493379830853128100000000 : Int) = (166270882289114271775301291537179809951015281 : Int) * 35405502791564920871873344957713282025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK) = N3.frac (166270882289114271775301291537179809951015281) (141622011166259683487493379830853128100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (141622011166259683487493379830853128100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1290878211177 : Int)-1) * 141622011166259683487493379830853128100000000 < (166270882289114271775301291537179809951015281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6924257910977046685702607931154790560045055 rfl
  have hInt18 : (166270882289114271775301291537179809951015281 : Int) * 1099511627776 ≤ (1290878211177 : Int) * 141622011166259683487493379830853128100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 134697753255282636801790771899698337539954944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK)) = N3.frac (1290878211177) 1099511627776 := root129_rup_cert (1290878211177 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082E0LogUp = N3.frac (1290878211177) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1290878211177 : Int) * 1099511627776 = (1290878211177 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082E0LogArgument / pow2z q11EdgeS004G025082E0LogK)) = q11EdgeS004G025082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082E0LogY_exact : logCoordinate q11EdgeS004G025082E0LogDown = q11EdgeS004G025082E0LogY := by
  have hBridge1 : q11EdgeS004G025082E0LogDown = N3.frac (161359776397) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((161359776397 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (23920822925 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082E0LogDown - (1 : Rat)) = N3.frac (23920822925) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((161359776397 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (298798729869 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082E0LogDown + (1 : Rat)) = N3.frac (298798729869) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23920822925 : Int) * 137438953472 * (298798729869 : Int) = (23920822925 : Int) * 137438953472 * (298798729869 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082E0LogDown - (1 : Rat)) / (q11EdgeS004G025082E0LogDown + (1 : Rat))) = N3.frac (23920822925) (298798729869) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082E0LogDown = ((q11EdgeS004G025082E0LogDown - (1 : Rat)) / (q11EdgeS004G025082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082E0LogDown = N3.frac (23920822925) (298798729869) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt23 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23920822925 : Int) * 298798729869 = (23920822925 : Int) * 298798729869 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082E0LogDown = q11EdgeS004G025082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082E0LogH0 : Rat := ((48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228 : Rat) / 48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853)
def q11EdgeS004G025082E0LogH1 : Rat := ((181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391 : Rat) / 543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173)
def q11EdgeS004G025082E0LogH2 : Rat := ((6116658538001130790200968619023655185385975449116050273113353317955168 : Rat) / 30443228147676767659754321543544171801457441796612063485774312799916465)
def q11EdgeS004G025082E0LogH3 : Rat := ((9791200985163149955328618688251504991568342959 : Rat) / 68196675510245196907955253373049719194150228213)
def q11EdgeS004G025082E0LogH4 : Rat := ((12188115340855392720116 : Rat) / 109120832298289328925419)
def q11EdgeS004G025082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082E0LogP1 : Rat := ((572205769409205555625 : Rat) / 89280680971327632757161)
def q11EdgeS004G025082E0LogP2 : Rat := ((327419442545180920438399988004364969140625 : Rat) / 7971039994703984054176588056590226918796779921)
def q11EdgeS004G025082E0LogP3 : Rat := ((187351294041098420732711004979772818201092099388100431884765625 : Rat) / 711659878776859503734516607511422197956147990050671613953165753764281)
def q11EdgeS004G025082E0LogP4 : Rat := ((107203491356597029815196874900452761289353179328442442587759793580598608551025390625 : Rat) / 63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241)
def q11EdgeS004G025082E0LogP5 : Rat := ((61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625 : Rat) / 5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801)
def q11EdgeS004G025082E0LogP6 : Rat := ((35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625 : Rat) / 506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961)
theorem q11EdgeS004G025082E0LogH6_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 6 0 = q11EdgeS004G025082E0LogH6 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082E0LogH5_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 5 1 = q11EdgeS004G025082E0LogH5 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (572205769409205555625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 89280680971327632757161 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH6)) = q11EdgeS004G025082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 5 0 q11EdgeS004G025082E0LogH6 q11EdgeS004G025082E0LogH5 q11EdgeS004G025082E0LogH6_exact hBridge32
theorem q11EdgeS004G025082E0LogH4_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 4 2 = q11EdgeS004G025082E0LogH4 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH4 = N3.frac (12188115340855392720116) (109120832298289328925419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (982087490684603960328771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (572205769409205555625 : Int) * (1 : Int) * (982087490684603960328771 : Int) = (572205769409205555625 : Int) * 89280680971327632757161 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH5) = N3.frac (572205769409205555625) (982087490684603960328771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (982087490684603960328771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (109120832298289328925419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 982087490684603960328771 + (572205769409205555625 : Int) * 9) * (109120832298289328925419 : Int) = (12188115340855392720116 : Int) * 9 * 982087490684603960328771 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH5)) = N3.frac (12188115340855392720116) (109120832298289328925419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (109120832298289328925419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (109120832298289328925419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12188115340855392720116 : Int) * 109120832298289328925419 = (12188115340855392720116 : Int) * 109120832298289328925419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH5)) = q11EdgeS004G025082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 4 1 q11EdgeS004G025082E0LogH5 q11EdgeS004G025082E0LogH4 q11EdgeS004G025082E0LogH5_exact hBridge32
theorem q11EdgeS004G025082E0LogH3_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 3 3 = q11EdgeS004G025082E0LogH3 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH3 = N3.frac (9791200985163149955328618688251504991568342959) (68196675510245196907955253373049719194150228213) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E0LogH4 = N3.frac (12188115340855392720116) (109120832298289328925419) := rfl
  have hInt19 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (109120832298289328925419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9742382215749313843993607624721388456307175459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (572205769409205555625 : Int) * (12188115340855392720116 : Int) * (9742382215749313843993607624721388456307175459 : Int) = (6974109916262301619287294790016647894452500 : Int) * 89280680971327632757161 * 109120832298289328925419 := rfl
  have hBridge23 : ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH4) = N3.frac (6974109916262301619287294790016647894452500) (9742382215749313843993607624721388456307175459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9742382215749313843993607624721388456307175459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68196675510245196907955253373049719194150228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9742382215749313843993607624721388456307175459 + (6974109916262301619287294790016647894452500 : Int) * 7) * (68196675510245196907955253373049719194150228213 : Int) = (9791200985163149955328618688251504991568342959 : Int) * 7 * 9742382215749313843993607624721388456307175459 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH4)) = N3.frac (9791200985163149955328618688251504991568342959) (68196675510245196907955253373049719194150228213) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68196675510245196907955253373049719194150228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68196675510245196907955253373049719194150228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9791200985163149955328618688251504991568342959 : Int) * 68196675510245196907955253373049719194150228213 = (9791200985163149955328618688251504991568342959 : Int) * 68196675510245196907955253373049719194150228213 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH4)) = q11EdgeS004G025082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 3 2 q11EdgeS004G025082E0LogH4 q11EdgeS004G025082E0LogH3 q11EdgeS004G025082E0LogH4_exact hBridge32
theorem q11EdgeS004G025082E0LogH2_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 2 4 = q11EdgeS004G025082E0LogH2 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH2 = N3.frac (6116658538001130790200968619023655185385975449116050273113353317955168) (30443228147676767659754321543544171801457441796612063485774312799916465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E0LogH3 = N3.frac (9791200985163149955328618688251504991568342959) (68196675510245196907955253373049719194150228213) := rfl
  have hInt19 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68196675510245196907955253373049719194150228213 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6088645629535353531950864308708834360291488359322412697154862559983293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (572205769409205555625 : Int) * (9791200985163149955328618688251504991568342959 : Int) * (6088645629535353531950864308708834360291488359322412697154862559983293 : Int) = (5602581693155451650020862062964165018897417958727515191698151594375 : Int) * 89280680971327632757161 * 68196675510245196907955253373049719194150228213 := rfl
  have hBridge23 : ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH3) = N3.frac (5602581693155451650020862062964165018897417958727515191698151594375) (6088645629535353531950864308708834360291488359322412697154862559983293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6088645629535353531950864308708834360291488359322412697154862559983293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (30443228147676767659754321543544171801457441796612063485774312799916465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6088645629535353531950864308708834360291488359322412697154862559983293 + (5602581693155451650020862062964165018897417958727515191698151594375 : Int) * 5) * (30443228147676767659754321543544171801457441796612063485774312799916465 : Int) = (6116658538001130790200968619023655185385975449116050273113353317955168 : Int) * 5 * 6088645629535353531950864308708834360291488359322412697154862559983293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH3)) = N3.frac (6116658538001130790200968619023655185385975449116050273113353317955168) (30443228147676767659754321543544171801457441796612063485774312799916465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (30443228147676767659754321543544171801457441796612063485774312799916465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30443228147676767659754321543544171801457441796612063485774312799916465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6116658538001130790200968619023655185385975449116050273113353317955168 : Int) * 30443228147676767659754321543544171801457441796612063485774312799916465 = (6116658538001130790200968619023655185385975449116050273113353317955168 : Int) * 30443228147676767659754321543544171801457441796612063485774312799916465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH3)) = q11EdgeS004G025082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 2 3 q11EdgeS004G025082E0LogH3 q11EdgeS004G025082E0LogH2 q11EdgeS004G025082E0LogH3_exact hBridge32
theorem q11EdgeS004G025082E0LogH1_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 1 5 = q11EdgeS004G025082E0LogH1 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH1 = N3.frac (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391) (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E0LogH2 = N3.frac (6116658538001130790200968619023655185385975449116050273113353317955168) (30443228147676767659754321543544171801457441796612063485774312799916465) := rfl
  have hInt19 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30443228147676767659754321543544171801457441796612063485774312799916465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (572205769409205555625 : Int) * (6116658538001130790200968619023655185385975449116050273113353317955168 : Int) * (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) = (699997460990064684457535163015156262741076681766170076101525725316804231208994762056044000 : Int) * 89280680971327632757161 * 30443228147676767659754321543544171801457441796612063485774312799916465 := rfl
  have hBridge23 : ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH2) = N3.frac (699997460990064684457535163015156262741076681766170076101525725316804231208994762056044000) (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 + (699997460990064684457535163015156262741076681766170076101525725316804231208994762056044000 : Int) * 3) * (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) = (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391 : Int) * 3 * 543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH2)) = N3.frac (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391) (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391 : Int) * 543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 = (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391 : Int) * 543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH2)) = q11EdgeS004G025082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 1 4 q11EdgeS004G025082E0LogH2 q11EdgeS004G025082E0LogH1 q11EdgeS004G025082E0LogH2_exact hBridge32
theorem q11EdgeS004G025082E0LogH0_exact : hsum (q11EdgeS004G025082E0LogY ^ 2) 0 6 = q11EdgeS004G025082E0LogH0 := by
  have hBridge1 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt2 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge6 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge8 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E0LogH0 = N3.frac (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228) (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E0LogH1 = N3.frac (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391) (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173) := rfl
  have hInt19 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (572205769409205555625 : Int) * (181899473460328129153385572511862435806443245495381268653264213041627569412456608105951414391 : Int) * (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) = (104083928166496423239772823957683410752414387391281928005902413794140710134883192416140123664438549074123775999375 : Int) * 89280680971327632757161 * 543598427998014193406784112046541838631106506440845295731488061948932295543742840031686111173 := rfl
  have hBridge23 : ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH1) = N3.frac (104083928166496423239772823957683410752414387391281928005902413794140710134883192416140123664438549074123775999375) (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 + (104083928166496423239772823957683410752414387391281928005902413794140710134883192416140123664438549074123775999375 : Int) * 1) * (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) = (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228 : Int) * 1 * 48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH1)) = N3.frac (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228) (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228 : Int) * 48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 = (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228 : Int) * 48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082E0LogY ^ 2) * q11EdgeS004G025082E0LogH1)) = q11EdgeS004G025082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 0 5 q11EdgeS004G025082E0LogH1 q11EdgeS004G025082E0LogH0 q11EdgeS004G025082E0LogH1_exact hBridge32
theorem q11EdgeS004G025082E0LogP0_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082E0LogP0 := by
  have hBridge1 : q11EdgeS004G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082E0LogP1_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082E0LogP1 := by
  have hBridge1 : q11EdgeS004G025082E0LogP1 = N3.frac (572205769409205555625) (89280680971327632757161) := rfl
  have hBridge2 : q11EdgeS004G025082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt4 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge8 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge10 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (572205769409205555625 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 1 * 89280680971327632757161 := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogP0 * (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (572205769409205555625 : Int) * 89280680971327632757161 = (572205769409205555625 : Int) * 89280680971327632757161 := rfl
  have hBridge19 : (q11EdgeS004G025082E0LogP0 * (q11EdgeS004G025082E0LogY ^ 2)) = q11EdgeS004G025082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 0 q11EdgeS004G025082E0LogP0 q11EdgeS004G025082E0LogP1 q11EdgeS004G025082E0LogP0_exact hBridge19
theorem q11EdgeS004G025082E0LogP2_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082E0LogP2 := by
  have hBridge1 : q11EdgeS004G025082E0LogP2 = N3.frac (327419442545180920438399988004364969140625) (7971039994703984054176588056590226918796779921) := rfl
  have hBridge2 : q11EdgeS004G025082E0LogP1 = N3.frac (572205769409205555625) (89280680971327632757161) := rfl
  have hBridge3 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt4 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge8 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge10 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge9.trans hBridge8
  have hInt11 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7971039994703984054176588056590226918796779921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (572205769409205555625 : Int) * (572205769409205555625 : Int) * (7971039994703984054176588056590226918796779921 : Int) = (327419442545180920438399988004364969140625 : Int) * 89280680971327632757161 * 89280680971327632757161 := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogP1 * (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (327419442545180920438399988004364969140625) (7971039994703984054176588056590226918796779921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7971039994703984054176588056590226918796779921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7971039994703984054176588056590226918796779921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (327419442545180920438399988004364969140625 : Int) * 7971039994703984054176588056590226918796779921 = (327419442545180920438399988004364969140625 : Int) * 7971039994703984054176588056590226918796779921 := rfl
  have hBridge19 : (q11EdgeS004G025082E0LogP1 * (q11EdgeS004G025082E0LogY ^ 2)) = q11EdgeS004G025082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 1 q11EdgeS004G025082E0LogP1 q11EdgeS004G025082E0LogP2 q11EdgeS004G025082E0LogP1_exact hBridge19
theorem q11EdgeS004G025082E0LogP3_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082E0LogP3 := by
  have hBridge1 : q11EdgeS004G025082E0LogP3 = N3.frac (187351294041098420732711004979772818201092099388100431884765625) (711659878776859503734516607511422197956147990050671613953165753764281) := rfl
  have hBridge2 : q11EdgeS004G025082E0LogP2 = N3.frac (327419442545180920438399988004364969140625) (7971039994703984054176588056590226918796779921) := rfl
  have hBridge3 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt4 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge8 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge10 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge9.trans hBridge8
  have hInt11 : (7971039994703984054176588056590226918796779921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (711659878776859503734516607511422197956147990050671613953165753764281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (327419442545180920438399988004364969140625 : Int) * (572205769409205555625 : Int) * (711659878776859503734516607511422197956147990050671613953165753764281 : Int) = (187351294041098420732711004979772818201092099388100431884765625 : Int) * 7971039994703984054176588056590226918796779921 * 89280680971327632757161 := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogP2 * (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (187351294041098420732711004979772818201092099388100431884765625) (711659878776859503734516607511422197956147990050671613953165753764281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (711659878776859503734516607511422197956147990050671613953165753764281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (711659878776859503734516607511422197956147990050671613953165753764281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (187351294041098420732711004979772818201092099388100431884765625 : Int) * 711659878776859503734516607511422197956147990050671613953165753764281 = (187351294041098420732711004979772818201092099388100431884765625 : Int) * 711659878776859503734516607511422197956147990050671613953165753764281 := rfl
  have hBridge19 : (q11EdgeS004G025082E0LogP2 * (q11EdgeS004G025082E0LogY ^ 2)) = q11EdgeS004G025082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 2 q11EdgeS004G025082E0LogP2 q11EdgeS004G025082E0LogP3 q11EdgeS004G025082E0LogP2_exact hBridge19
theorem q11EdgeS004G025082E0LogP4_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082E0LogP4 := by
  have hBridge1 : q11EdgeS004G025082E0LogP4 = N3.frac (107203491356597029815196874900452761289353179328442442587759793580598608551025390625) (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241) := rfl
  have hBridge2 : q11EdgeS004G025082E0LogP3 = N3.frac (187351294041098420732711004979772818201092099388100431884765625) (711659878776859503734516607511422197956147990050671613953165753764281) := rfl
  have hBridge3 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt4 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge8 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge10 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge9.trans hBridge8
  have hInt11 : (711659878776859503734516607511422197956147990050671613953165753764281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (187351294041098420732711004979772818201092099388100431884765625 : Int) * (572205769409205555625 : Int) * (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 : Int) = (107203491356597029815196874900452761289353179328442442587759793580598608551025390625 : Int) * 711659878776859503734516607511422197956147990050671613953165753764281 * 89280680971327632757161 := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogP3 * (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (107203491356597029815196874900452761289353179328442442587759793580598608551025390625) (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (107203491356597029815196874900452761289353179328442442587759793580598608551025390625 : Int) * 63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 = (107203491356597029815196874900452761289353179328442442587759793580598608551025390625 : Int) * 63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 := rfl
  have hBridge19 : (q11EdgeS004G025082E0LogP3 * (q11EdgeS004G025082E0LogY ^ 2)) = q11EdgeS004G025082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 3 q11EdgeS004G025082E0LogP3 q11EdgeS004G025082E0LogP4 q11EdgeS004G025082E0LogP3_exact hBridge19
theorem q11EdgeS004G025082E0LogP5_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082E0LogP5 := by
  have hBridge1 : q11EdgeS004G025082E0LogP5 = N3.frac (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625) (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801) := rfl
  have hBridge2 : q11EdgeS004G025082E0LogP4 = N3.frac (107203491356597029815196874900452761289353179328442442587759793580598608551025390625) (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241) := rfl
  have hBridge3 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt4 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge8 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge10 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge9.trans hBridge8
  have hInt11 : (63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (107203491356597029815196874900452761289353179328442442587759793580598608551025390625 : Int) * (572205769409205555625 : Int) * (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 : Int) = (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625 : Int) * 63537478597170490138455285823621773346492968285293605994589513734290787790827085198508766241 * 89280680971327632757161 := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogP4 * (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625) (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625 : Int) * 5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 = (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625 : Int) * 5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 := rfl
  have hBridge19 : (q11EdgeS004G025082E0LogP4 * (q11EdgeS004G025082E0LogY ^ 2)) = q11EdgeS004G025082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 4 q11EdgeS004G025082E0LogP4 q11EdgeS004G025082E0LogP5 q11EdgeS004G025082E0LogP4_exact hBridge19
theorem q11EdgeS004G025082E0LogP6_exact : (q11EdgeS004G025082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082E0LogP6 := by
  have hBridge1 : q11EdgeS004G025082E0LogP6 = N3.frac (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625) (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961) := rfl
  have hBridge2 : q11EdgeS004G025082E0LogP5 = N3.frac (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625) (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801) := rfl
  have hBridge3 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hInt4 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge8 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge10 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge9.trans hBridge8
  have hInt11 : (5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61342456255054720914036828283562698984151156237701570577122996758024099442453621213327736759185791015625 : Int) * (572205769409205555625 : Int) * (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 : Int) = (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625 : Int) * 5672669356356536112642976986504642387845417261518463060858329202393650047730278841788728797777720380100167267801801 * 89280680971327632757161 := rfl
  have hBridge15 : (q11EdgeS004G025082E0LogP5 * (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625) (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625 : Int) * 506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 = (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625 : Int) * 506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 := rfl
  have hBridge19 : (q11EdgeS004G025082E0LogP5 * (q11EdgeS004G025082E0LogY ^ 2)) = q11EdgeS004G025082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0LogY ^ 2) 5 q11EdgeS004G025082E0LogP5 q11EdgeS004G025082E0LogP6 q11EdgeS004G025082E0LogP5_exact hBridge19
def q11EdgeS004G025082E0LogPositive : QI := ⟨((425167684385 : Rat) / 274877906944), ((850335368771 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082E0LogPositive_exact : logPos q11EdgeS004G025082E0LogArgument q11EdgeS004G025082E0LogK = q11EdgeS004G025082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082E0LogArgument q11EdgeS004G025082E0LogK q11EdgeS004G025082E0LogDown q11EdgeS004G025082E0LogUp q11EdgeS004G025082E0LogY q11EdgeS004G025082E0LogH0 q11EdgeS004G025082E0LogP6 q11EdgeS004G025082E0LogPositive
    q11EdgeS004G025082E0LogDown_exact q11EdgeS004G025082E0LogUp_exact q11EdgeS004G025082E0LogY_exact q11EdgeS004G025082E0LogH0_exact q11EdgeS004G025082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E0LogDown = N3.frac (161359776397) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G025082E0LogUp = N3.frac (1290878211177) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082E0LogY = N3.frac (23920822925) (298798729869) := rfl
  have hBridge7 : q11EdgeS004G025082E0LogH0 = N3.frac (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228) (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853) := rfl
  have hBridge8 : q11EdgeS004G025082E0LogP6 = N3.frac (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625) (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (161359776397 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 161359776396 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (298798729869 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 298798729868 rfl
  have hInt15 : (0 : Int) * 298798729869 ≤ (23920822925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23920822925 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G025082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23920822925 : Int) * (48636921754772416498074131486275179395652095402604799226460496700939813340716157727719708726873824023264443733859228 : Int) * (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) = (1163435192912991248724779902806355634146002289030915986051338516090727956005823901691153516488125933278119839006272419865201900 : Int) * 298798729869 * 48532837826605920074834358662317495984899681015213517298454594287145672630581274535303568603209385474190319957859853 := rfl
  have hBridge21 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0) = N3.frac (1163435192912991248724779902806355634146002289030915986051338516090727956005823901691153516488125933278119839006272419865201900) (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1163435192912991248724779902806355634146002289030915986051338516090727956005823901691153516488125933278119839006272419865201900 : Int) * (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) = (2326870385825982497449559805612711268292004578061831972102677032181455912011647803382307032976251866556239678012544839730403800 : Int) * 1 * 14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) = N3.frac (2326870385825982497449559805612711268292004578061831972102677032181455912011647803382307032976251866556239678012544839730403800) (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (151329539908264757272081820510370171021847601934910362962626054824050794574166802348707983721626475546109225937647201799278887746540311615317359978109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23920822925 : Int) * (35100507378874120612948750008724692411429720459567370941825293928456454544333970862696397443212536537735352575778961181640625 : Int) * (151329539908264757272081820510370171021847601934910362962626054824050794574166802348707983721626475546109225937647201799278887746540311615317359978109 : Int) = (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * 298798729869 * 506459783060694363905203955123744632860581933663662480334390443185136505203417981496627309285031609948437086198098834259535959321311446961 := rfl
  have hBridge31 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) = N3.frac (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125) (151329539908264757272081820510370171021847601934910362962626054824050794574166802348707983721626475546109225937647201799278887746540311615317359978109) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (298798729869 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (23920822925 : Int) * (23920822925 : Int) * (89280680971327632757161 : Int) = (572205769409205555625 : Int) * 298798729869 * 298798729869 := rfl
  have hBridge36 : (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) = N3.frac (572205769409205555625) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G025082E0LogY ^ 2) = (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogY) := pow_two q11EdgeS004G025082E0LogY
  have hBridge38 : (q11EdgeS004G025082E0LogY ^ 2) = N3.frac (572205769409205555625) (89280680971327632757161) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 89280680971327632757161 - (572205769409205555625 : Int) * 1) * (89280680971327632757161 : Int) = (88708475201918427201536 : Int) * 1 * 89280680971327632757161 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2)) = N3.frac (88708475201918427201536) (89280680971327632757161) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (151329539908264757272081820510370171021847601934910362962626054824050794574166802348707983721626475546109225937647201799278887746540311615317359978109 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (89280680971327632757161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (150359658911889309626683210167980908952547759949845271353015163376534506603151022629406606830192679718070697031671636936816689970595983334757822889984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (88708475201918427201536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * 89280680971327632757161 * (150359658911889309626683210167980908952547759949845271353015163376534506603151022629406606830192679718070697031671636936816689970595983334757822889984 : Int) = (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * 151329539908264757272081820510370171021847601934910362962626054824050794574166802348707983721626475546109225937647201799278887746540311615317359978109 * (88708475201918427201536 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))) = N3.frac (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125) (150359658911889309626683210167980908952547759949845271353015163376534506603151022629406606830192679718070697031671636936816689970595983334757822889984) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (150359658911889309626683210167980908952547759949845271353015163376534506603151022629406606830192679718070697031671636936816689970595983334757822889984 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * (75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 : Int) = (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * 1 * 150359658911889309626683210167980908952547759949845271353015163376534506603151022629406606830192679718070697031671636936816689970595983334757822889984 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2)))) = N3.frac (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125) (75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G025082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G025082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G025082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1290878211177 : Int) * 137438953472 - (161359776397 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS004G025082E0LogUp - q11EdgeS004G025082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1290878211176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (161359776397 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1290878211176 : Int) = (1 : Int) * 1099511627776 * (161359776397 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G025082E0LogUp - q11EdgeS004G025082E0LogDown) / q11EdgeS004G025082E0LogDown) = N3.frac (1) (1290878211176) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((2326870385825982497449559805612711268292004578061831972102677032181455912011647803382307032976251866556239678012544839730403800 : Int) * 75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 - (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * 14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257) * (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) = (928859057635986739256987368426244868462221706070882535964187193419431680873271552298473293652683530194879128331926448680116486144195424348607598799975 : Int) * 14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 * 75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) = N3.frac (928859057635986739256987368426244868462221706070882535964187193419431680873271552298473293652683530194879128331926448680116486144195424348607598799975) (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G025082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((928859057635986739256987368426244868462221706070882535964187193419431680873271552298473293652683530194879128331926448680116486144195424348607598799975 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384) * (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 : Int) = (4269554533138410418314153651116164810527811437654167340714685475680861390264287117366611943325477450685555868267157902345822330925263567163534081284790394067301728403 : Int) * 5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogK : Rat) * L2.lo)) = N3.frac (4269554533138410418314153651116164810527811437654167340714685475680861390264287117366611943325477450685555868267157902345822330925263567163534081284790394067301728403) (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((2326870385825982497449559805612711268292004578061831972102677032181455912011647803382307032976251866556239678012544839730403800 : Int) * 75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 + (839633021587703725047439511058795572248901589195560702407193332348684467728324479068670011274509829659259949477651174366474151611328125 : Int) * 14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257) * (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) = (928859057636116042742311874799902174146924760589008866808923309767602388646453249706503455622460105376615402845693974712336044425047861367955743331225 : Int) * 14501550299528007373556635798861665672304531890729051434618292969566830455397360878323899498982070816748085884583245679907049257 * 75179829455944654813341605083990454476273879974922635676507581688267253301575511314703303415096339859035348515835818468408344985297991667378911444992 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) = N3.frac (928859057636116042742311874799902174146924760589008866808923309767602388646453249706503455622460105376615402845693974712336044425047861367955743331225) (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1290878211176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((928859057636116042742311874799902174146924760589008866808923309767602388646453249706503455622460105376615402845693974712336044425047861367955743331225 : Int) * 1290878211176 + (1 : Int) * 5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384) * (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) = (928859057640600468010311444105096201776037106131534501663398772916235085085883060433149664141772096198934354965970785444367711921548713751220422464409 : Int) * 5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 * 1290878211176 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogUp - q11EdgeS004G025082E0LogDown) / q11EdgeS004G025082E0LogDown)) = N3.frac (928859057640600468010311444105096201776037106131534501663398772916235085085883060433149664141772096198934354965970785444367711921548713751220422464409) (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G025082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((928859057640600468010311444105096201776037106131534501663398772916235085085883060433149664141772096198934354965970785444367711921548713751220422464409 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384) * (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 : Int) = (4269554533140610415627129424648587262574716005011987134267350116590505274020349470364711045106145325377766797832572890435642558285412953305667655194630925758269456237 : Int) * 5788846868107738420627303591467264994673088758069042947091083789996578504221314371232154362962418169145721835719358022067442563867945358388176181264384 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogUp - q11EdgeS004G025082E0LogDown) / q11EdgeS004G025082E0LogDown)) + ((q11EdgeS004G025082E0LogK : Rat) * L2.hi)) = N3.frac (4269554533140610415627129424648587262574716005011987134267350116590505274020349470364711045106145325377766797832572890435642558285412953305667655194630925758269456237) (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1700670737540 : Int) * 2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 ≤ (4269554533138410418314153651116164810527811437654167340714685475680861390264287117366611943325477450685555868267157902345822330925263567163534081284790394067301728403 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1398978194564580489842384925985357120017270686564697908299330102728632968313769857068521140623726252607923691399738962900712298044775755979551931907416692520782921728 rfl
  have hInt114 : (4269554533138410418314153651116164810527811437654167340714685475680861390264287117366611943325477450685555868267157902345822330925263567163534081284790394067301728403 : Int) * 1099511627776 < ((1700670737540 : Int)+1) * 2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1361359095296973856541331462463007612092318297957665252354301007461080750206067699404330785685105042951826787210947349806922896670698066799233860092583307479217078271 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogK : Rat) * L2.lo))) = N3.frac (1700670737540) 1099511627776 := root129_rdn_cert (1700670737540 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1700670737542 : Int)-1) * 2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 < (4269554533140610415627129424648587262574716005011987134267350116590505274020349470364711045106145325377766797832572890435642558285412953305667655194630925758269456237 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1057563531395845026545216300118336345633158353604904056446766957649561902886589533221304245578129111855691040374943730161340054993764680429933804024656919966265638911 rfl
  have hInt118 : (4269554533140610415627129424648587262574716005011987134267350116590505274020349470364711045106145325377766797832572890435642558285412953305667655194630925758269456237 : Int) * 1099511627776 ≤ (1700670737542 : Int) * 2760337289861554346383716388448364732109588984522363160653631110189713718519837556472851926308831295559750478610686312707635194715473822778785792000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1702773758465709319838500088330028386476430630917459104206864152540151815633248023251547680730702183704059438235742582546295139721709142348851987975343080033734361088 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogUp - q11EdgeS004G025082E0LogDown) / q11EdgeS004G025082E0LogDown)) + ((q11EdgeS004G025082E0LogK : Rat) * L2.hi))) = N3.frac (1700670737542) 1099511627776 := root129_rup_cert (1700670737542 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G025082E0LogPositive.lo = N3.frac (425167684385) (274877906944) := rfl
  have hBridge121 : q11EdgeS004G025082E0LogPositive.hi = N3.frac (850335368771) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1700670737540 : Int) * 274877906944 = (425167684385 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogK : Rat) * L2.lo))) = q11EdgeS004G025082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1700670737542 : Int) * 549755813888 = (850335368771 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G025082E0LogY * q11EdgeS004G025082E0LogP6) / ((1 : Rat) - (q11EdgeS004G025082E0LogY ^ 2))))) + ((q11EdgeS004G025082E0LogUp - q11EdgeS004G025082E0LogDown) / q11EdgeS004G025082E0LogDown)) + ((q11EdgeS004G025082E0LogK : Rat) * L2.hi))) = q11EdgeS004G025082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G025082E0LogValue : QI := ⟨((425167684385 : Rat) / 274877906944), ((850335368771 : Rat) / 549755813888)⟩
theorem q11EdgeS004G025082E0LogValue_exact : logI q11EdgeS004G025082E0LogArgument = q11EdgeS004G025082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082E0LogArgument q11EdgeS004G025082E0LogK q11EdgeS004G025082E0LogPositive q11EdgeS004G025082E0LogValue q11EdgeS004G025082E0LogK_exact q11EdgeS004G025082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E0LogArgument = N3.frac (166270882289114271775301291537179809951015281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (166270882289114271775301291537179809951015281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 166270882289114271775301291537179809951015280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082E0LogPositive.lo = N3.frac (425167684385) (274877906944) := rfl
  have hBridge10 : q11EdgeS004G025082E0LogPositive.hi = N3.frac (850335368771) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G025082E0LogValue.lo = N3.frac (425167684385) (274877906944) := rfl
  have hBridge12 : q11EdgeS004G025082E0LogValue.hi = N3.frac (850335368771) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (425167684385 : Int) * 274877906944 = (425167684385 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS004G025082E0LogPositive.lo = q11EdgeS004G025082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (850335368771 : Int) * 549755813888 = (850335368771 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G025082E0LogPositive.hi = q11EdgeS004G025082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082E0AtanMagnitude : Rat := ((11889272100022710336409 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082E0AtanReduced : Rat := ((4991602069550000000000 : Rat) / 11889272100022710336409)
def q11EdgeS004G025082E0AtanRatio : Rat := ((-1906067960922710336409 : Rat) / 28770146269595420672818)
def q11EdgeS004G025082E0AtanDown : Rat := ((-72844394559 : Rat) / 1099511627776)
def q11EdgeS004G025082E0AtanUp : Rat := ((-36422197279 : Rat) / 549755813888)
def q11EdgeS004G025082E0AtanIndex : Nat := 2
theorem q11EdgeS004G025082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082E0AtanArgument = q11EdgeS004G025082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082E0AtanArgument = N3.frac (11889272100022710336409) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (0 : Int) * 4991602069550000000000 ≤ (11889272100022710336409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11889272100022710336409 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082E0AtanMagnitude = N3.frac (11889272100022710336409) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11889272100022710336409 : Int) * 4991602069550000000000 = (11889272100022710336409 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082E0AtanArgument = q11EdgeS004G025082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082E0AtanMagnitude = q11EdgeS004G025082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G025082E0AtanMagnitude = N3.frac (11889272100022710336409) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt5 : (1 : Int) * 4991602069550000000000 < (11889272100022710336409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6897670030472710336408 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 4991602069550000000000 * (11889272100022710336409 : Int) = (4991602069550000000000 : Int) * 1 * (11889272100022710336409 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082E0AtanMagnitude) = N3.frac (4991602069550000000000) (11889272100022710336409) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082E0AtanReduced = N3.frac (4991602069550000000000) (11889272100022710336409) := rfl
  have hInt14 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (4991602069550000000000 : Int) * 11889272100022710336409 = (4991602069550000000000 : Int) * 11889272100022710336409 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082E0AtanMagnitude) = q11EdgeS004G025082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082E0AtanIndex_exact : atIdx q11EdgeS004G025082E0AtanReduced = q11EdgeS004G025082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G025082E0AtanReduced = N3.frac (4991602069550000000000) (11889272100022710336409) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (11889272100022710336409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11889272100022710336408 rfl
  have hInt12 : (1 : Int) * 11889272100022710336409 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28043544456377289663591 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (11889272100022710336409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11889272100022710336408 rfl
  have hInt24 : (3 : Int) * 11889272100022710336409 ≤ (4991602069550000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4265000256331868990773 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (11889272100022710336409 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11889272100022710336408 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (4991602069550000000000 : Int) * 8 < (5 : Int) * 11889272100022710336409 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19513543943713551682044 rfl
  have hBridge37 : q11EdgeS004G025082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G025082E0AtanIndex]
theorem q11EdgeS004G025082E0AtanRatio_exact : (q11EdgeS004G025082E0AtanReduced - (q11EdgeS004G025082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082E0AtanReduced * ((q11EdgeS004G025082E0AtanIndex : Rat) / 4)) = q11EdgeS004G025082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G025082E0AtanReduced = N3.frac (4991602069550000000000) (11889272100022710336409) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G025082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G025082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G025082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23778544200045420672818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((4991602069550000000000 : Int) * 2 - (1 : Int) * 11889272100022710336409) * (23778544200045420672818 : Int) = (-1906067960922710336409 : Int) * 11889272100022710336409 * 2 := rfl
  have hBridge16 : (q11EdgeS004G025082E0AtanReduced - ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1906067960922710336409) (23778544200045420672818) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4991602069550000000000 : Int) * (1 : Int) * (11889272100022710336409 : Int) = (2495801034775000000000 : Int) * 11889272100022710336409 * 2 := rfl
  have hBridge22 : (q11EdgeS004G025082E0AtanReduced * ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (2495801034775000000000) (11889272100022710336409) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 11889272100022710336409 + (2495801034775000000000 : Int) * 1) * (11889272100022710336409 : Int) = (14385073134797710336409 : Int) * 1 * 11889272100022710336409 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082E0AtanReduced * ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (14385073134797710336409) (11889272100022710336409) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (23778544200045420672818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11889272100022710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28770146269595420672818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14385073134797710336409 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-1906067960922710336409 : Int) * 11889272100022710336409 * (28770146269595420672818 : Int) = (-1906067960922710336409 : Int) * 23778544200045420672818 * (14385073134797710336409 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082E0AtanReduced - ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082E0AtanReduced * ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1906067960922710336409) (28770146269595420672818) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082E0AtanRatio = N3.frac (-1906067960922710336409) (28770146269595420672818) := rfl
  have hInt35 : (28770146269595420672818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (28770146269595420672818 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-1906067960922710336409 : Int) * 28770146269595420672818 = (-1906067960922710336409 : Int) * 28770146269595420672818 := rfl
  have hBridge38 : ((q11EdgeS004G025082E0AtanReduced - ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082E0AtanReduced * ((q11EdgeS004G025082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082E0AtanDown_exact : rdn q11EdgeS004G025082E0AtanRatio = q11EdgeS004G025082E0AtanDown := by
  have hBridge1 : q11EdgeS004G025082E0AtanRatio = N3.frac (-1906067960922710336409) (28770146269595420672818) := rfl
  have hInt2 : 0 < (28770146269595420672818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-72844394559 : Int) * 28770146269595420672818 ≤ (-1906067960922710336409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16740407879539489900878 rfl
  have hInt4 : (-1906067960922710336409 : Int) * 1099511627776 < ((-72844394559 : Int)+1) * 28770146269595420672818 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12029738390055930771939 rfl
  have hBridge5 : (rdn q11EdgeS004G025082E0AtanRatio) = N3.frac (-72844394559) 1099511627776 := root129_rdn_cert (-72844394559 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72844394559 : Int) * 1099511627776 = (-72844394559 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082E0AtanRatio) = q11EdgeS004G025082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082E0AtanUp_exact : rup q11EdgeS004G025082E0AtanRatio = q11EdgeS004G025082E0AtanUp := by
  have hBridge1 : q11EdgeS004G025082E0AtanRatio = N3.frac (-1906067960922710336409) (28770146269595420672818) := rfl
  have hInt2 : 0 < (28770146269595420672818 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-72844394558 : Int)-1) * 28770146269595420672818 < (-1906067960922710336409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16740407879539489900877 rfl
  have hInt4 : (-1906067960922710336409 : Int) * 1099511627776 ≤ (-72844394558 : Int) * 28770146269595420672818 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029738390055930771940 rfl
  have hBridge5 : (rup q11EdgeS004G025082E0AtanRatio) = N3.frac (-72844394558) 1099511627776 := root129_rup_cert (-72844394558 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082E0AtanUp = N3.frac (-36422197279) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-72844394558 : Int) * 549755813888 = (-36422197279 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082E0AtanRatio) = q11EdgeS004G025082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082E0AtanH0 : Rat := ((992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G025082E0AtanH1 : Rat := ((820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G025082E0AtanH2 : Rat := ((135622140290931479984297079724621184616407379021119301992445830672939869277 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G025082E0AtanH3 : Rat := ((16021831817860711578132793280138004414482356345095 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G025082E0AtanH4 : Rat := ((13250427263392915502527607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G025082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082E0AtanP1 : Rat := ((5306305818667268804481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G025082E0AtanP2 : Rat := ((28156881441222113803220117198349503005679361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G025082E0AtanP3 : Rat := ((149409023827081336121482551173298243487476260333822481367686016641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G025082E0AtanP4 : Rat := ((792809972495038300528406222501684978969484513127790383389367356410479863447421141368321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G025082E0AtanP5 : Rat := ((4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G025082E0AtanP6 : Rat := ((22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G025082E0AtanH6_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 6 0 = q11EdgeS004G025082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082E0AtanH5_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 5 1 = q11EdgeS004G025082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5306305818667268804481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH6)) = q11EdgeS004G025082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E0AtanDown ^ 2) 5 0 q11EdgeS004G025082E0AtanH6 q11EdgeS004G025082E0AtanH5 q11EdgeS004G025082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f7fcbabe97cb4efd : q11EdgeS004G025082E0AtanH4 = N3.frac (13250427263392915502527607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanH4_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 4 2 = q11EdgeS004G025082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH4 = N3.frac (13250427263392915502527607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7fcbabe97cb4efd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5306305818667268804481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5306305818667268804481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH5) = N3.frac (-5306305818667268804481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5306305818667268804481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13250427263392915502527607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH5)) = N3.frac (13250427263392915502527607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13250427263392915502527607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13250427263392915502527607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH5)) = q11EdgeS004G025082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E0AtanDown ^ 2) 4 1 q11EdgeS004G025082E0AtanH5 q11EdgeS004G025082E0AtanH4 q11EdgeS004G025082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb0d499bc39911ce : q11EdgeS004G025082E0AtanH3 = N3.frac (16021831817860711578132793280138004414482356345095) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanH3_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 3 3 = q11EdgeS004G025082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH3 = N3.frac (16021831817860711578132793280138004414482356345095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb0d499bc39911ce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E0AtanH4 = N3.frac (13250427263392915502527607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_f7fcbabe97cb4efd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5306305818667268804481 : Int) * (13250427263392915502527607 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-7812313254174360301105697105872685961843089663 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH4) = N3.frac (-7812313254174360301105697105872685961843089663) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-7812313254174360301105697105872685961843089663 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16021831817860711578132793280138004414482356345095 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH4)) = N3.frac (16021831817860711578132793280138004414482356345095) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16021831817860711578132793280138004414482356345095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16021831817860711578132793280138004414482356345095 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH4)) = q11EdgeS004G025082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E0AtanDown ^ 2) 3 2 q11EdgeS004G025082E0AtanH4 q11EdgeS004G025082E0AtanH3 q11EdgeS004G025082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_78826928383b4796 : q11EdgeS004G025082E0AtanH2 = N3.frac (135622140290931479984297079724621184616407379021119301992445830672939869277) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanH2_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 2 4 = q11EdgeS004G025082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH2 = N3.frac (135622140290931479984297079724621184616407379021119301992445830672939869277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78826928383b4796
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E0AtanH3 = N3.frac (16021831817860711578132793280138004414482356345095) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fb0d499bc39911ce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-5306305818667268804481 : Int) * (16021831817860711578132793280138004414482356345095 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-85016739400822678723365566516708220461776207660671556583569365318370695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH3) = N3.frac (-85016739400822678723365566516708220461776207660671556583569365318370695) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-85016739400822678723365566516708220461776207660671556583569365318370695 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135622140290931479984297079724621184616407379021119301992445830672939869277 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH3)) = N3.frac (135622140290931479984297079724621184616407379021119301992445830672939869277) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135622140290931479984297079724621184616407379021119301992445830672939869277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135622140290931479984297079724621184616407379021119301992445830672939869277 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH3)) = q11EdgeS004G025082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E0AtanDown ^ 2) 2 3 q11EdgeS004G025082E0AtanH3 q11EdgeS004G025082E0AtanH2 q11EdgeS004G025082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6a68f130147545c6 : q11EdgeS004G025082E0AtanH1 = N3.frac (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanH1_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 1 5 = q11EdgeS004G025082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH1 = N3.frac (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a68f130147545c6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E0AtanH2 = N3.frac (135622140290931479984297079724621184616407379021119301992445830672939869277) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_78826928383b4796
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5306305818667268804481 : Int) * (135622140290931479984297079724621184616407379021119301992445830672939869277 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-719652552165878348293110452958177122817082096117492637411303220040636214234990099876064211830237 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH2) = N3.frac (-719652552165878348293110452958177122817082096117492637411303220040636214234990099876064211830237) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-719652552165878348293110452958177122817082096117492637411303220040636214234990099876064211830237 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH2)) = N3.frac (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH2)) = q11EdgeS004G025082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E0AtanDown ^ 2) 1 4 q11EdgeS004G025082E0AtanH2 q11EdgeS004G025082E0AtanH1 q11EdgeS004G025082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_0dffb9992844221e : q11EdgeS004G025082E0AtanH0 = N3.frac (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanH0_exact : hsum (-q11EdgeS004G025082E0AtanDown ^ 2) 0 6 = q11EdgeS004G025082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge8 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (-5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E0AtanH0 = N3.frac (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dffb9992844221e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E0AtanH1 = N3.frac (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6a68f130147545c6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-5306305818667268804481 : Int) * (820196051173052746677204025516403032753589994818958838517377109351432685782841641459212210835091049 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-1450737026262495584340135964163053714151756673405093940943656765887389341835208193391517143910106149372143733636338063523 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH1) = N3.frac (-1450737026262495584340135964163053714151756673405093940943656765887389341835208193391517143910106149372143733636338063523) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-1450737026262495584340135964163053714151756673405093940943656765887389341835208193391517143910106149372143733636338063523 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH1)) = N3.frac (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082E0AtanDown ^ 2)) * q11EdgeS004G025082E0AtanH1)) = q11EdgeS004G025082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E0AtanDown ^ 2) 0 5 q11EdgeS004G025082E0AtanH1 q11EdgeS004G025082E0AtanH0 q11EdgeS004G025082E0AtanH1_exact hBridge33
theorem q11EdgeS004G025082E0AtanP0_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c65f014adcaf05ec : q11EdgeS004G025082E0AtanP1 = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanP1_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP1 = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c65f014adcaf05ec
  have hBridge2 : q11EdgeS004G025082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge10 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5306305818667268804481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0AtanP0 * (q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5306305818667268804481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5306305818667268804481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E0AtanP0 * (q11EdgeS004G025082E0AtanDown ^ 2)) = q11EdgeS004G025082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0AtanDown ^ 2) 0 q11EdgeS004G025082E0AtanP0 q11EdgeS004G025082E0AtanP1 q11EdgeS004G025082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_952d0f1be9019ee0 : q11EdgeS004G025082E0AtanP2 = N3.frac (28156881441222113803220117198349503005679361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanP2_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP2 = N3.frac (28156881441222113803220117198349503005679361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_952d0f1be9019ee0
  have hBridge2 : q11EdgeS004G025082E0AtanP1 = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c65f014adcaf05ec
  have hBridge3 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge10 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5306305818667268804481 : Int) * (5306305818667268804481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (28156881441222113803220117198349503005679361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0AtanP1 * (q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (28156881441222113803220117198349503005679361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (28156881441222113803220117198349503005679361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (28156881441222113803220117198349503005679361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E0AtanP1 * (q11EdgeS004G025082E0AtanDown ^ 2)) = q11EdgeS004G025082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0AtanDown ^ 2) 1 q11EdgeS004G025082E0AtanP1 q11EdgeS004G025082E0AtanP2 q11EdgeS004G025082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_699d664be967f7f1 : q11EdgeS004G025082E0AtanP3 = N3.frac (149409023827081336121482551173298243487476260333822481367686016641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanP3_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP3 = N3.frac (149409023827081336121482551173298243487476260333822481367686016641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_699d664be967f7f1
  have hBridge2 : q11EdgeS004G025082E0AtanP2 = N3.frac (28156881441222113803220117198349503005679361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_952d0f1be9019ee0
  have hBridge3 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge10 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (28156881441222113803220117198349503005679361 : Int) * (5306305818667268804481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (149409023827081336121482551173298243487476260333822481367686016641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0AtanP2 * (q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (149409023827081336121482551173298243487476260333822481367686016641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (149409023827081336121482551173298243487476260333822481367686016641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (149409023827081336121482551173298243487476260333822481367686016641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E0AtanP2 * (q11EdgeS004G025082E0AtanDown ^ 2)) = q11EdgeS004G025082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0AtanDown ^ 2) 2 q11EdgeS004G025082E0AtanP2 q11EdgeS004G025082E0AtanP3 q11EdgeS004G025082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a44c5e78b8e62d88 : q11EdgeS004G025082E0AtanP4 = N3.frac (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanP4_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP4 = N3.frac (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a44c5e78b8e62d88
  have hBridge2 : q11EdgeS004G025082E0AtanP3 = N3.frac (149409023827081336121482551173298243487476260333822481367686016641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_699d664be967f7f1
  have hBridge3 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge10 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (149409023827081336121482551173298243487476260333822481367686016641 : Int) * (5306305818667268804481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0AtanP3 * (q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E0AtanP3 * (q11EdgeS004G025082E0AtanDown ^ 2)) = q11EdgeS004G025082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0AtanDown ^ 2) 3 q11EdgeS004G025082E0AtanP3 q11EdgeS004G025082E0AtanP4 q11EdgeS004G025082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_185f34da0a1dea50 : q11EdgeS004G025082E0AtanP5 = N3.frac (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanP5_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP5 = N3.frac (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_185f34da0a1dea50
  have hBridge2 : q11EdgeS004G025082E0AtanP4 = N3.frac (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a44c5e78b8e62d88
  have hBridge3 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge10 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (792809972495038300528406222501684978969484513127790383389367356410479863447421141368321 : Int) * (5306305818667268804481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0AtanP4 * (q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E0AtanP4 * (q11EdgeS004G025082E0AtanDown ^ 2)) = q11EdgeS004G025082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0AtanDown ^ 2) 4 q11EdgeS004G025082E0AtanP4 q11EdgeS004G025082E0AtanP5 q11EdgeS004G025082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e683dbff87d015ca : q11EdgeS004G025082E0AtanP6 = N3.frac (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanP6_exact : (q11EdgeS004G025082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G025082E0AtanP6 = N3.frac (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e683dbff87d015ca
  have hBridge2 : q11EdgeS004G025082E0AtanP5 = N3.frac (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_185f34da0a1dea50
  have hBridge3 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-72844394559 : Int) * (-72844394559 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5306305818667268804481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E0AtanDown ^ 2) = (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanDown) := pow_two q11EdgeS004G025082E0AtanDown
  have hBridge10 : (q11EdgeS004G025082E0AtanDown ^ 2) = N3.frac (5306305818667268804481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4206892170147859072754093112225989129378003933395935047319075601761600692221844669521007039394942046156246401 : Int) * (5306305818667268804481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E0AtanP5 * (q11EdgeS004G025082E0AtanDown ^ 2)) = N3.frac (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E0AtanP5 * (q11EdgeS004G025082E0AtanDown ^ 2)) = q11EdgeS004G025082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E0AtanDown ^ 2) 5 q11EdgeS004G025082E0AtanP5 q11EdgeS004G025082E0AtanP6 q11EdgeS004G025082E0AtanP5_exact hBridge19
def q11EdgeS004G025082E0AtanSeries : QI := ⟨((-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519 : Rat) / (5005 * 2 ^ 520)), ((-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G025082E0AtanShifted : QI := ⟨((651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857 : Rat) / (477313995361328125 * 2 ^ 520)), ((130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G025082E0AtanPositive : QI := ⟨((384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989 : Rat) / (95462799072265625 * 2 ^ 520)), ((1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G025082E0AtanValue : QI := ⟨((1290060985267 : Rat) / 1099511627776), ((1290060985269 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_9ff456de1a0b0af3 : q11EdgeS004G025082E0AtanSeries.lo = N3.frac (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9da850e1b585669 : q11EdgeS004G025082E0AtanSeries.hi = N3.frac (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanSeries_exact : atser q11EdgeS004G025082E0AtanRatio = q11EdgeS004G025082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082E0AtanRatio q11EdgeS004G025082E0AtanDown q11EdgeS004G025082E0AtanUp q11EdgeS004G025082E0AtanH0 q11EdgeS004G025082E0AtanP6 q11EdgeS004G025082E0AtanSeries
    q11EdgeS004G025082E0AtanDown_exact q11EdgeS004G025082E0AtanUp_exact q11EdgeS004G025082E0AtanH0_exact q11EdgeS004G025082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E0AtanDown = N3.frac (-72844394559) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G025082E0AtanUp = N3.frac (-36422197279) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G025082E0AtanH0 = N3.frac (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0dffb9992844221e
  have hBridge7 : q11EdgeS004G025082E0AtanP6 = N3.frac (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e683dbff87d015ca
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-72844394559 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 72844394558 rfl
  have hBridge11 : q11EdgeS004G025082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-72844394559 : Int) * (992715466037197311433188745256996517902784973565845958498860195502261945134648651739021943868942958953450577475871446886237 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-72313757092835165124573202727018794205399575819366868167506511432946646308359156769114695975948431888270095580158777979343260014784483 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanH0) = N3.frac (-72313757092835165124573202727018794205399575819366868167506511432946646308359156769114695975948431888270095580158777979343260014784483) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082E0AtanDown) = N3.frac (72844394559) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-72844394559) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (72844394559 : Int) * (22323056400961358426954171125196785959117649324063497358914537297459160543063120668043379254624101085383963063404819475325728922881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) = N3.frac (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) / (13 : Rat)) = N3.frac (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-72313757092835165124573202727018794205399575819366868167506511432946646308359156769114695975948431888270095580158777979343260014784483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanH0) - (((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) / (13 : Rat))) = N3.frac (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-72313757092835165124573202727018794205399575819366868167506511432946646308359156769114695975948431888270095580158777979343260014784483 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1626109528234439700165669222054639662924637290862681054782224990857036638787814672384779580951513344694409553401743003802794762702621647004479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1136485584817295800285093341096480419389851577080226078459725987754118749811890195618405070690185174513746102315957689937685070061681665902515827751263261146689 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanH0) + (((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) / (13 : Rat))) = N3.frac (-1136485584817295800285093341096480419389851577080226078459725987754118749811890195618405070690185174513746102315957689937685070061681665902515827751263261146689) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-36422197279 : Int) * 1099511627776 - (-72844394559 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G025082E0AtanUp - q11EdgeS004G025082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1136485584817295800285093341096480419389851577080226078459725987754118749811890195618405070690185174513746102315957689937685070061681665902515827751263261146689 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanH0) + (((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G025082E0AtanUp - q11EdgeS004G025082E0AtanDown)) = N3.frac (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082E0AtanSeries.lo = N3.frac (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ff456de1a0b0af3
  have hBridge53 : q11EdgeS004G025082E0AtanSeries.hi = N3.frac (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9da850e1b585669
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanH0) - (((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) / (13 : Rat))) = q11EdgeS004G025082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082E0AtanDown * q11EdgeS004G025082E0AtanH0) + (((-q11EdgeS004G025082E0AtanDown) * q11EdgeS004G025082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G025082E0AtanUp - q11EdgeS004G025082E0AtanDown)) = q11EdgeS004G025082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_563fd217bf4a58da : q11EdgeS004G025082E0AtanShifted.lo = N3.frac (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2c673ac895e12658 : q11EdgeS004G025082E0AtanShifted.hi = N3.frac (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanShifted_exact : atanS q11EdgeS004G025082E0AtanReduced = q11EdgeS004G025082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082E0AtanReduced q11EdgeS004G025082E0AtanRatio q11EdgeS004G025082E0AtanIndex q11EdgeS004G025082E0AtanSeries q11EdgeS004G025082E0AtanShifted
    q11EdgeS004G025082E0AtanIndex_exact q11EdgeS004G025082E0AtanRatio_exact q11EdgeS004G025082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082E0AtanSeries.lo = N3.frac (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9ff456de1a0b0af3
  have hBridge9 : q11EdgeS004G025082E0AtanSeries.hi = N3.frac (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9da850e1b585669
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1136485584817297052389430081615049546955152559152766530430439952018530932125133155536616937307482910794023434981233104633041189403794594054483108769931454595519 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G025082E0AtanSeries.lo) = N3.frac (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1136485584801671448790761799978415525254736779719954344755687807144068669228965210065612143761483042467913325000302756147422429914089948784240989883305278815809 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G025082E0AtanSeries.hi) = N3.frac (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082E0AtanShifted.lo = N3.frac (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_563fd217bf4a58da
  have hBridge21 : q11EdgeS004G025082E0AtanShifted.hi = N3.frac (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c673ac895e12658
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G025082E0AtanSeries.lo) = q11EdgeS004G025082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G025082E0AtanSeries.hi) = q11EdgeS004G025082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_49fc5b4f75ee52cb : q11EdgeS004G025082E0AtanPositive.lo = N3.frac (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_152082e051815007 : q11EdgeS004G025082E0AtanPositive.hi = N3.frac (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G025082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E0AtanPositive_exact : atanP q11EdgeS004G025082E0AtanMagnitude = q11EdgeS004G025082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082E0AtanMagnitude q11EdgeS004G025082E0AtanReduced q11EdgeS004G025082E0AtanShifted q11EdgeS004G025082E0AtanPositive
    q11EdgeS004G025082E0AtanReduced_exact q11EdgeS004G025082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E0AtanMagnitude = N3.frac (11889272100022710336409) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (1 : Int) * 4991602069550000000000 < (11889272100022710336409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6897670030472710336408 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082E0AtanShifted.lo = N3.frac (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_563fd217bf4a58da
  have hBridge24 : q11EdgeS004G025082E0AtanShifted.hi = N3.frac (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2c673ac895e12658
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (130245000576715991635347388382638595149030632693040845640173662003366101420275418471350840945543643848763940341912016879224542872867350260050557498964743259369392521007389059 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082E0AtanShifted.hi) = N3.frac (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (651225002882089784492059108567673826678975987353743220872742460606480576845184161155046687546087845995095067969927893833926989542391386718431344255459524604413513193091743857 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082E0AtanShifted.lo) = N3.frac (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082E0AtanPositive.lo = N3.frac (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49fc5b4f75ee52cb
  have hBridge46 : q11EdgeS004G025082E0AtanPositive.hi = N3.frac (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_152082e051815007
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082E0AtanShifted.hi) = q11EdgeS004G025082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082E0AtanShifted.lo) = q11EdgeS004G025082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082E0AtanValue_exact : atanI q11EdgeS004G025082E0AtanArgument = q11EdgeS004G025082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082E0AtanArgument q11EdgeS004G025082E0AtanMagnitude q11EdgeS004G025082E0AtanPositive q11EdgeS004G025082E0AtanValue
    q11EdgeS004G025082E0AtanMagnitude_exact q11EdgeS004G025082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E0AtanArgument = N3.frac (11889272100022710336409) (4991602069550000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt7 : (0 : Int) * 4991602069550000000000 ≤ (11889272100022710336409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11889272100022710336409 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082E0AtanPositive.lo = N3.frac (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_49fc5b4f75ee52cb
  have hBridge10 : q11EdgeS004G025082E0AtanPositive.hi = N3.frac (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_152082e051815007
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1290060985267 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176506903505611781844427976557490396339650121475827222739362271685535557789811542629051694261551617662585504938322779857986847164450380721787850546599975643786796942925758464 rfl
  have hInt13 : (384452176722406162364051914458814703893845652061001966757332611922692057561606840475507069003342741739828878013595829663224995248460029637885081878337811054930272361929188989 : Int) * 1099511627776 < ((1290060985267 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 151159496344792019343892312094952278797235747333083562687915194260887435230296380314763641980271388468218252142845983250035800215792747122850335065096561956213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G025082E0AtanPositive.lo) = N3.frac (1290060985267) 1099511627776 := root129_rdn_cert (1290060985267 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1290060985269 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 882665820991949611832629023442793950332671121692033049957362725918037970511628941960400042745029870291298243868357714523445409253971808123760719685910543089444454360204443647 rfl
  have hInt17 : (1922260883613520985513129065635852763565113443632781907993211055744032987699909070227903437023846780021464407213656914031590794991274731848947418815559325163200765861883559823 : Int) * 1099511627776 ≤ (1290060985269 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 755666178260069394108972419819419425351758222352520877179024603814076994588910672758676638464085160362720541537486101016667827647243831099430208372572144910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G025082E0AtanPositive.hi) = N3.frac (1290060985269) 1099511627776 := root129_rup_cert (1290060985269 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082E0AtanValue.lo = N3.frac (1290060985267) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G025082E0AtanValue.hi = N3.frac (1290060985269) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1290060985267 : Int) * 1099511627776 = (1290060985267 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082E0AtanPositive.lo) = q11EdgeS004G025082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1290060985269 : Int) * 1099511627776 = (1290060985269 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082E0AtanPositive.hi) = q11EdgeS004G025082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082E0 : EV := ⟨⟨((292168007913 : Rat) / 549755813888), ((292168007915 : Rat) / 549755813888)⟩, ⟨((425167684385 : Rat) / 549755813888), ((850335368771 : Rat) / 1099511627776)⟩, ⟨((1290060985267 : Rat) / 1099511627776), ((1290060985269 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082E0AtU_exact : edge q11EdgeS004G025082E0U q11EdgeS004G025082Y = q11EdgeS004G025082E0 := by
  refine q11Edge082_exact q11EdgeS004G025082E0U q11EdgeS004G025082Y q11EdgeS004G025082E0LogArgument q11EdgeS004G025082E0AtanArgument q11EdgeS004G025082E0LogValue q11EdgeS004G025082E0AtanValue q11EdgeS004G025082E0
    q11EdgeS004G025082E0LogArgument_exact q11EdgeS004G025082E0AtanArgument_exact q11EdgeS004G025082E0LogValue_exact q11EdgeS004G025082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E0U = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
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
  have hInt17 : 0 < (5950252330075164205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950252330075164204999 rfl
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (11889272100022710336409 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11889272100022710336409 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082E0LogValue.lo = N3.frac (425167684385) (274877906944) := rfl
  have hBridge25 : q11EdgeS004G025082E0LogValue.hi = N3.frac (850335368771) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (425167684385 : Int) * (549755813888 : Int) = (425167684385 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) = N3.frac (425167684385) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (850335368771 : Int) * (1099511627776 : Int) = (850335368771 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) = N3.frac (850335368771) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082E0AtanValue.lo = N3.frac (1290060985267) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082E0AtanValue.hi = N3.frac (1290060985269) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((425167684385 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-124588129503 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) - (1 : Rat)) = N3.frac (-124588129503) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (11889272100022710336409 : Int) * (-124588129503 : Int) * (3271185812559440317735019479040000 : Int) = (-1481262172094034204633581187974727 : Int) * 5950252330075164205000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1481262172094034204633581187974727) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (1290060985267 : Int) * (10222455664248250992921935872 : Int) = (10061673568600733217687265625 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.lo) = N3.frac (10061673568600733217687265625) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (3271185812559440317735019479040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1481262172094034204633581187974727 : Int) * 10222455664248250992921935872 + (10061673568600733217687265625 : Int) * 3271185812559440317735019479040000) * (3271185812559440317735019479040000 : Int) = (1738473369858200425026343812025273 : Int) * 3271185812559440317735019479040000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.lo)) = N3.frac (1738473369858200425026343812025273) (3271185812559440317735019479040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((850335368771 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-249176259005 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) - (1 : Rat)) = N3.frac (-249176259005) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1308474325023776127094007791616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (11889272100022710336409 : Int) * (-249176259005 : Int) * (1308474325023776127094007791616000 : Int) = (-592504868835235827433427933122609 : Int) * 5950252330075164205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) - (1 : Rat))) = N3.frac (-592504868835235827433427933122609) (1308474325023776127094007791616000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (1290060985269 : Int) * (10222455664248250992921935872 : Int) = (10061673568616331974154609375 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.hi) = N3.frac (10061673568616331974154609375) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1308474325023776127094007791616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1308474325023776127094007791616000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-592504868835235827433427933122609 : Int) * 10222455664248250992921935872 + (10061673568616331974154609375 : Int) * 1308474325023776127094007791616000) * (1308474325023776127094007791616000 : Int) = (695389347947654665258362066877391 : Int) * 1308474325023776127094007791616000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.hi)) = N3.frac (695389347947654665258362066877391) (1308474325023776127094007791616000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3271185812559440317735019479040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (584336015826 : Int) * 3271185812559440317735019479040000 ≤ (1738473369858200425026343812025273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 498256553057521662997164193742848 rfl
  have hInt80 : (1738473369858200425026343812025273 : Int) * 1099511627776 < ((584336015826 : Int)+1) * 3271185812559440317735019479040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2772929259501918654737855285297151 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.lo))) = N3.frac (584336015826) 1099511627776 := root129_rdn_cert (584336015826 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1308474325023776127094007791616000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((584336015830 : Int)-1) * 1308474325023776127094007791616000 < (695389347947654665258362066877391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083688036785619055155642332348415 rfl
  have hInt84 : (695389347947654665258362066877391 : Int) * 1099511627776 ≤ (584336015830 : Int) * 1308474325023776127094007791616000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224786288238157071938365459267584 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.hi))) = N3.frac (584336015830) 1099511627776 := root129_rup_cert (584336015830 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082E0.g.lo = N3.frac (292168007913) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (584336015826 : Int) * 549755813888 = (292168007913 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.lo))) = q11EdgeS004G025082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082E0.g.hi = N3.frac (292168007915) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (584336015830 : Int) * 549755813888 = (292168007915 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E0AtanValue.hi))) = q11EdgeS004G025082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082E0.l.lo = N3.frac (425167684385) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (425167684385 : Int) * 549755813888 = (425167684385 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.lo) = q11EdgeS004G025082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082E0.l.hi = N3.frac (850335368771) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (850335368771 : Int) * 1099511627776 = (850335368771 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E0LogValue.hi) = q11EdgeS004G025082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082E0.a.lo = N3.frac (1290060985267) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1290060985267 : Int) * 1099511627776 = (1290060985267 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082E0AtanValue.lo = q11EdgeS004G025082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082E0.a.hi = N3.frac (1290060985269) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1290060985269 : Int) * 1099511627776 = (1290060985269 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082E0AtanValue.hi = q11EdgeS004G025082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082E0_exact : edge (q11EdgeS004G025082X) q11EdgeS004G025082Y = q11EdgeS004G025082E0 := by
  rw [q11EdgeS004G025082E0U_exact]
  exact q11EdgeS004G025082E0AtU_exact

end Li2Lean.P0.Q11Data
end
