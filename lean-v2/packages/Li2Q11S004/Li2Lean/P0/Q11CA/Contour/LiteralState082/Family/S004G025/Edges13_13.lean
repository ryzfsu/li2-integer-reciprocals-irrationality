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
def q11EdgeS004G025082F04U : Rat := ((38665407585360949258909 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082F04LogArgument : Rat := ((1519929834962823875688773139217036956315870281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082F04AtanArgument : Rat := ((398612449333618033597 : Rat) / 51459815150000000000)
theorem q11EdgeS004G025082F04U_exact : q11EdgeS004G025082X + frequencyEdge 4 = q11EdgeS004G025082F04U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 2 + (9 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (38665407585360949258909 : Int) * 5950252330075164205000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G025082X + frequencyEdge 4) = N3.frac (38665407585360949258909) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082F04U = N3.frac (38665407585360949258909) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38665407585360949258909 : Int) * 5950252330075164205000 = (38665407585360949258909 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X + frequencyEdge 4) = q11EdgeS004G025082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082F04LogArgument_exact : q11EdgeS004G025082F04U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082F04LogArgument := by
  have hBridge1 : q11EdgeS004G025082F04U = N3.frac (38665407585360949258909) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (38665407585360949258909 : Int) * (38665407585360949258909 : Int) * (35405502791564920871873344957713282025000000 : Int) = (1495013743742088032651570639217036956315870281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082F04U * q11EdgeS004G025082F04U) = N3.frac (1495013743742088032651570639217036956315870281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04U ^ 2) = (q11EdgeS004G025082F04U * q11EdgeS004G025082F04U) := pow_two q11EdgeS004G025082F04U
  have hBridge8 : (q11EdgeS004G025082F04U ^ 2) = N3.frac (1495013743742088032651570639217036956315870281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1495013743742088032651570639217036956315870281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (1519929834962823875688773139217036956315870281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082F04U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (1519929834962823875688773139217036956315870281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082F04LogArgument = N3.frac (1519929834962823875688773139217036956315870281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1519929834962823875688773139217036956315870281 : Int) * 35405502791564920871873344957713282025000000 = (1519929834962823875688773139217036956315870281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082F04U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082F04AtanArgument_exact : q11EdgeS004G025082F04U / q11EdgeS004G025082Y = q11EdgeS004G025082F04AtanArgument := by
  have hBridge1 : q11EdgeS004G025082F04U = N3.frac (38665407585360949258909) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (51459815150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (38665407585360949258909 : Int) * 1190050466015032841 * (51459815150000000000 : Int) = (398612449333618033597 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082F04U / q11EdgeS004G025082Y) = N3.frac (398612449333618033597) (51459815150000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082F04AtanArgument = N3.frac (398612449333618033597) (51459815150000000000) := rfl
  have hInt10 : (51459815150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (51459815150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (398612449333618033597 : Int) * 51459815150000000000 = (398612449333618033597 : Int) * 51459815150000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082F04U / q11EdgeS004G025082Y) = q11EdgeS004G025082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082F04LogK : Int := 6
def q11EdgeS004G025082F04LogDown : Rat := ((368759001775 : Rat) / 549755813888)
def q11EdgeS004G025082F04LogUp : Rat := ((737518003551 : Rat) / 1099511627776)
def q11EdgeS004G025082F04LogY : Rat := ((-180996812113 : Rat) / 918514815663)
theorem q11EdgeS004G025082F04LogK_exact : logRed q11EdgeS004G025082F04LogArgument = q11EdgeS004G025082F04LogK := by
  have hBridge1 : q11EdgeS004G025082F04LogArgument = N3.frac (1519929834962823875688773139217036956315870281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8815540975219107568101280745705562479216121 : Int) * 1519929834962823875688773139217036956315870281 + (-378444102840561709540219006152737580406407392 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082F04LogArgument.num = (1519929834962823875688773139217036956315870281 : Int) ∧ q11EdgeS004G025082F04LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (8815540975219107568101280745705562479216121) (-378444102840561709540219006152737580406407392) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 150 ≤ 1519929834962823875688773139217036956315870281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1519929834962823875688773139217036956315870281 : Nat) < 2 ^ (150 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1519929834962823875688773139217036956315870281 = 150 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt12 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt13 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge14 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (6 : Int) = (64 : Rat) := hBridge14
  have hBridge16 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2265952178660154935799894077293650049600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1519929834962823875688773139217036956315870281 : Int) * 1 * (2265952178660154935799894077293650049600000000 : Int) = (1519929834962823875688773139217036956315870281 : Int) * 35405502791564920871873344957713282025000000 * (64 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082F04LogArgument / pow2z (6 : Int)) = N3.frac (1519929834962823875688773139217036956315870281) (2265952178660154935799894077293650049600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2265952178660154935799894077293650049600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2265952178660154935799894077293650049599999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1519929834962823875688773139217036956315870281 : Int) * 3 ≤ (4 : Int) * 2265952178660154935799894077293650049600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4504019209752148116133256891523489329452389157 rfl
  have hBridge42 : (q11EdgeS004G025082F04LogArgument / pow2z (6 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2265952178660154935799894077293650049600000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2265952178660154935799894077293650049599999999 rfl
  have hInt45 : (2 : Int) * 2265952178660154935799894077293650049600000000 ≤ (1519929834962823875688773139217036956315870281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27885147568161755466531263063810769747610843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082F04LogArgument / pow2z (6 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (150 : Int) - 144 = 6 := rfl
  have he : (Nat.log2 q11EdgeS004G025082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082F04LogArgument.den : Int) = 6 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1519929834962823875688773139217036956315870281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 6
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082F04LogArgument (6) he hBridge42 hBridge46
theorem q11EdgeS004G025082F04LogDown_exact : rdn (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK) = q11EdgeS004G025082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogArgument = N3.frac (1519929834962823875688773139217036956315870281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2265952178660154935799894077293650049600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1519929834962823875688773139217036956315870281 : Int) * 1 * (2265952178660154935799894077293650049600000000 : Int) = (1519929834962823875688773139217036956315870281 : Int) * 35405502791564920871873344957713282025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK) = N3.frac (1519929834962823875688773139217036956315870281) (2265952178660154935799894077293650049600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2265952178660154935799894077293650049600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (737518003550 : Int) * 2265952178660154935799894077293650049600000000 ≤ (1519929834962823875688773139217036956315870281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 71133819343725281827594317060660604372525056 rfl
  have hInt18 : (1519929834962823875688773139217036956315870281 : Int) * 1099511627776 < ((737518003550 : Int)+1) * 2265952178660154935799894077293650049600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2194818359316429653972299760232989445227474943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK)) = N3.frac (737518003550) 1099511627776 := root129_rdn_cert (737518003550 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F04LogDown = N3.frac (368759001775) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737518003550 : Int) * 549755813888 = (368759001775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK)) = q11EdgeS004G025082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F04LogUp_exact : rup (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK) = q11EdgeS004G025082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS004G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS004G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogArgument = N3.frac (1519929834962823875688773139217036956315870281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2265952178660154935799894077293650049600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1519929834962823875688773139217036956315870281 : Int) * 1 * (2265952178660154935799894077293650049600000000 : Int) = (1519929834962823875688773139217036956315870281 : Int) * 35405502791564920871873344957713282025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK) = N3.frac (1519929834962823875688773139217036956315870281) (2265952178660154935799894077293650049600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2265952178660154935799894077293650049600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((737518003551 : Int)-1) * 2265952178660154935799894077293650049600000000 < (1519929834962823875688773139217036956315870281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71133819343725281827594317060660604372525055 rfl
  have hInt18 : (1519929834962823875688773139217036956315870281 : Int) * 1099511627776 ≤ (737518003551 : Int) * 2265952178660154935799894077293650049600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2194818359316429653972299760232989445227474944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK)) = N3.frac (737518003551) 1099511627776 := root129_rup_cert (737518003551 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082F04LogUp = N3.frac (737518003551) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (737518003551 : Int) * 1099511627776 = (737518003551 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082F04LogArgument / pow2z q11EdgeS004G025082F04LogK)) = q11EdgeS004G025082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082F04LogY_exact : logCoordinate q11EdgeS004G025082F04LogDown = q11EdgeS004G025082F04LogY := by
  have hBridge1 : q11EdgeS004G025082F04LogDown = N3.frac (368759001775) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((368759001775 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-180996812113 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082F04LogDown - (1 : Rat)) = N3.frac (-180996812113) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((368759001775 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (918514815663 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082F04LogDown + (1 : Rat)) = N3.frac (918514815663) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-180996812113 : Int) * 549755813888 * (918514815663 : Int) = (-180996812113 : Int) * 549755813888 * (918514815663 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082F04LogDown - (1 : Rat)) / (q11EdgeS004G025082F04LogDown + (1 : Rat))) = N3.frac (-180996812113) (918514815663) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082F04LogDown = ((q11EdgeS004G025082F04LogDown - (1 : Rat)) / (q11EdgeS004G025082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082F04LogDown = N3.frac (-180996812113) (918514815663) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt23 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-180996812113 : Int) * 918514815663 = (-180996812113 : Int) * 918514815663 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082F04LogDown = q11EdgeS004G025082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082F04LogH0 : Rat := ((55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796 : Rat) / 54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955)
def q11EdgeS004G025082F04LogH1 : Rat := ((22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689 : Rat) / 65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195)
def q11EdgeS004G025082F04LogH2 : Rat := ((15853787638717636227756639220201860637053341079422229108682988506531211296 : Rat) / 77064873533668915116852308836326641707895067487620078568384235789179966155)
def q11EdgeS004G025082F04LogH3 : Rat := ((2691178292170294518414293518190760069139827975677 : Rat) / 18268973000749331819804094824594180375543768561199)
def q11EdgeS004G025082F04LogH4 : Rat := ((354637138758237080857340 : Rat) / 3093454710838927857141753)
def q11EdgeS004G025082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F04LogP1 : Rat := ((32759845995068623524769 : Rat) / 843669466592434870129569)
def q11EdgeS004G025082F04LogP2 : Rat := ((1073207509620613732231137725088461721556503361 : Rat) / 711778168860363577394964733425747287358848125761)
def q11EdgeS004G025082F04LogP3 : Rat := ((35158112735922434027392966609779398762954280162725230284626615248609 : Rat) / 600505508054562974936511497425921883438143383020416196636760278876727009)
def q11EdgeS004G025082F04LogP4 : Rat := ((1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321 : Rat) / 506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121)
def q11EdgeS004G025082F04LogP5 : Rat := ((37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849 : Rat) / 427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849)
def q11EdgeS004G025082F04LogP6 : Rat := ((1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881 : Rat) / 360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081)
theorem q11EdgeS004G025082F04LogH6_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 6 0 = q11EdgeS004G025082F04LogH6 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082F04LogH5_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 5 1 = q11EdgeS004G025082F04LogH5 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32759845995068623524769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 843669466592434870129569 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH6)) = q11EdgeS004G025082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 5 0 q11EdgeS004G025082F04LogH6 q11EdgeS004G025082F04LogH5 q11EdgeS004G025082F04LogH6_exact hBridge32
theorem q11EdgeS004G025082F04LogH4_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 4 2 = q11EdgeS004G025082F04LogH4 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH4 = N3.frac (354637138758237080857340) (3093454710838927857141753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9280364132516783571425259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32759845995068623524769 : Int) * (1 : Int) * (9280364132516783571425259 : Int) = (32759845995068623524769 : Int) * 843669466592434870129569 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH5) = N3.frac (32759845995068623524769) (9280364132516783571425259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9280364132516783571425259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3093454710838927857141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9280364132516783571425259 + (32759845995068623524769 : Int) * 9) * (3093454710838927857141753 : Int) = (354637138758237080857340 : Int) * 9 * 9280364132516783571425259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH5)) = N3.frac (354637138758237080857340) (3093454710838927857141753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3093454710838927857141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3093454710838927857141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (354637138758237080857340 : Int) * 3093454710838927857141753 = (354637138758237080857340 : Int) * 3093454710838927857141753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH5)) = q11EdgeS004G025082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 4 1 q11EdgeS004G025082F04LogH5 q11EdgeS004G025082F04LogH4 q11EdgeS004G025082F04LogH5_exact hBridge32
theorem q11EdgeS004G025082F04LogH3_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 3 3 = q11EdgeS004G025082F04LogH3 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH3 = N3.frac (2691178292170294518414293518190760069139827975677) (18268973000749331819804094824594180375543768561199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F04LogH4 = N3.frac (354637138758237080857340) (3093454710838927857141753) := rfl
  have hInt19 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3093454710838927857141753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2609853285821333117114870689227740053649109794457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32759845995068623524769 : Int) * (354637138758237080857340 : Int) * (2609853285821333117114870689227740053649109794457 : Int) = (11617858049851628757060404137574287927245454460 : Int) * 843669466592434870129569 * 3093454710838927857141753 := rfl
  have hBridge23 : ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH4) = N3.frac (11617858049851628757060404137574287927245454460) (2609853285821333117114870689227740053649109794457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2609853285821333117114870689227740053649109794457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (18268973000749331819804094824594180375543768561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2609853285821333117114870689227740053649109794457 + (11617858049851628757060404137574287927245454460 : Int) * 7) * (18268973000749331819804094824594180375543768561199 : Int) = (2691178292170294518414293518190760069139827975677 : Int) * 7 * 2609853285821333117114870689227740053649109794457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH4)) = N3.frac (2691178292170294518414293518190760069139827975677) (18268973000749331819804094824594180375543768561199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (18268973000749331819804094824594180375543768561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18268973000749331819804094824594180375543768561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2691178292170294518414293518190760069139827975677 : Int) * 18268973000749331819804094824594180375543768561199 = (2691178292170294518414293518190760069139827975677 : Int) * 18268973000749331819804094824594180375543768561199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH4)) = q11EdgeS004G025082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 3 2 q11EdgeS004G025082F04LogH4 q11EdgeS004G025082F04LogH3 q11EdgeS004G025082F04LogH4_exact hBridge32
theorem q11EdgeS004G025082F04LogH2_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 2 4 = q11EdgeS004G025082F04LogH2 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH2 = N3.frac (15853787638717636227756639220201860637053341079422229108682988506531211296) (77064873533668915116852308836326641707895067487620078568384235789179966155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F04LogH3 = N3.frac (2691178292170294518414293518190760069139827975677) (18268973000749331819804094824594180375543768561199) := rfl
  have hInt19 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (18268973000749331819804094824594180375543768561199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15412974706733783023370461767265328341579013497524015713676847157835993231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32759845995068623524769 : Int) * (2691178292170294518414293518190760069139827975677 : Int) * (15412974706733783023370461767265328341579013497524015713676847157835993231 : Int) = (88162586396770640877235490587306459094865516379642679001228269739043613 : Int) * 843669466592434870129569 * 18268973000749331819804094824594180375543768561199 := rfl
  have hBridge23 : ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH3) = N3.frac (88162586396770640877235490587306459094865516379642679001228269739043613) (15412974706733783023370461767265328341579013497524015713676847157835993231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15412974706733783023370461767265328341579013497524015713676847157835993231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (77064873533668915116852308836326641707895067487620078568384235789179966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15412974706733783023370461767265328341579013497524015713676847157835993231 + (88162586396770640877235490587306459094865516379642679001228269739043613 : Int) * 5) * (77064873533668915116852308836326641707895067487620078568384235789179966155 : Int) = (15853787638717636227756639220201860637053341079422229108682988506531211296 : Int) * 5 * 15412974706733783023370461767265328341579013497524015713676847157835993231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH3)) = N3.frac (15853787638717636227756639220201860637053341079422229108682988506531211296) (77064873533668915116852308836326641707895067487620078568384235789179966155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (77064873533668915116852308836326641707895067487620078568384235789179966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (77064873533668915116852308836326641707895067487620078568384235789179966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15853787638717636227756639220201860637053341079422229108682988506531211296 : Int) * 77064873533668915116852308836326641707895067487620078568384235789179966155 = (15853787638717636227756639220201860637053341079422229108682988506531211296 : Int) * 77064873533668915116852308836326641707895067487620078568384235789179966155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH3)) = q11EdgeS004G025082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 2 3 q11EdgeS004G025082F04LogH3 q11EdgeS004G025082F04LogH2 q11EdgeS004G025082F04LogH3_exact hBridge32
theorem q11EdgeS004G025082F04LogH1_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 1 5 = q11EdgeS004G025082F04LogH1 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH1 = N3.frac (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689) (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F04LogH2 = N3.frac (15853787638717636227756639220201860637053341079422229108682988506531211296) (77064873533668915116852308836326641707895067487620078568384235789179966155) := rfl
  have hInt19 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (77064873533668915116852308836326641707895067487620078568384235789179966155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32759845995068623524769 : Int) * (15853787638717636227756639220201860637053341079422229108682988506531211296 : Int) * (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) = (519367641482912404900448250925662436739151763590686005250798757285766433572511246416642628590624 : Int) * 843669466592434870129569 * 77064873533668915116852308836326641707895067487620078568384235789179966155 := rfl
  have hBridge23 : ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH2) = N3.frac (519367641482912404900448250925662436739151763590686005250798757285766433572511246416642628590624) (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 + (519367641482912404900448250925662436739151763590686005250798757285766433572511246416642628590624 : Int) * 3) * (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) = (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689 : Int) * 3 * 65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH2)) = N3.frac (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689) (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689 : Int) * 65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 = (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689 : Int) * 65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH2)) = q11EdgeS004G025082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 1 4 q11EdgeS004G025082F04LogH2 q11EdgeS004G025082F04LogH1 q11EdgeS004G025082F04LogH2_exact hBridge32
theorem q11EdgeS004G025082F04LogH0_exact : hsum (q11EdgeS004G025082F04LogY ^ 2) 0 6 = q11EdgeS004G025082F04LogH0 := by
  have hBridge1 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt2 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge6 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge8 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082F04LogH0 = N3.frac (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796) (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082F04LogH1 = N3.frac (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689) (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195) := rfl
  have hInt19 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (32759845995068623524769 : Int) * (22191794557204214065202087566255048859638358974484616744179617606095598908147871557286670590169689 : Int) * (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) = (726999772048212149704498139994314333170046421672632877167390643929836075603591272720807323419980864998723608501004526841 : Int) * 843669466592434870129569 * 65017280747163904980904917945988159268697621632681792216786456546429497423726080932610083884737195 := rfl
  have hBridge23 : ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH1) = N3.frac (726999772048212149704498139994314333170046421672632877167390643929836075603591272720807323419980864998723608501004526841) (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 + (726999772048212149704498139994314333170046421672632877167390643929836075603591272720807323419980864998723608501004526841 : Int) * 1) * (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) = (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796 : Int) * 1 * 54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH1)) = N3.frac (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796) (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796 : Int) * 54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 = (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796 : Int) * 54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082F04LogY ^ 2) * q11EdgeS004G025082F04LogH1)) = q11EdgeS004G025082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 0 5 q11EdgeS004G025082F04LogH1 q11EdgeS004G025082F04LogH0 q11EdgeS004G025082F04LogH1_exact hBridge32
theorem q11EdgeS004G025082F04LogP0_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F04LogP0 := by
  have hBridge1 : q11EdgeS004G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082F04LogP1_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F04LogP1 := by
  have hBridge1 : q11EdgeS004G025082F04LogP1 = N3.frac (32759845995068623524769) (843669466592434870129569) := rfl
  have hBridge2 : q11EdgeS004G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt4 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge8 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge10 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (32759845995068623524769 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 1 * 843669466592434870129569 := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogP0 * (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (32759845995068623524769 : Int) * 843669466592434870129569 = (32759845995068623524769 : Int) * 843669466592434870129569 := rfl
  have hBridge19 : (q11EdgeS004G025082F04LogP0 * (q11EdgeS004G025082F04LogY ^ 2)) = q11EdgeS004G025082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 0 q11EdgeS004G025082F04LogP0 q11EdgeS004G025082F04LogP1 q11EdgeS004G025082F04LogP0_exact hBridge19
theorem q11EdgeS004G025082F04LogP2_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F04LogP2 := by
  have hBridge1 : q11EdgeS004G025082F04LogP2 = N3.frac (1073207509620613732231137725088461721556503361) (711778168860363577394964733425747287358848125761) := rfl
  have hBridge2 : q11EdgeS004G025082F04LogP1 = N3.frac (32759845995068623524769) (843669466592434870129569) := rfl
  have hBridge3 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt4 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge8 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge10 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge9.trans hBridge8
  have hInt11 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (711778168860363577394964733425747287358848125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (32759845995068623524769 : Int) * (32759845995068623524769 : Int) * (711778168860363577394964733425747287358848125761 : Int) = (1073207509620613732231137725088461721556503361 : Int) * 843669466592434870129569 * 843669466592434870129569 := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogP1 * (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (1073207509620613732231137725088461721556503361) (711778168860363577394964733425747287358848125761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (711778168860363577394964733425747287358848125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (711778168860363577394964733425747287358848125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1073207509620613732231137725088461721556503361 : Int) * 711778168860363577394964733425747287358848125761 = (1073207509620613732231137725088461721556503361 : Int) * 711778168860363577394964733425747287358848125761 := rfl
  have hBridge19 : (q11EdgeS004G025082F04LogP1 * (q11EdgeS004G025082F04LogY ^ 2)) = q11EdgeS004G025082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 1 q11EdgeS004G025082F04LogP1 q11EdgeS004G025082F04LogP2 q11EdgeS004G025082F04LogP1_exact hBridge19
theorem q11EdgeS004G025082F04LogP3_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F04LogP3 := by
  have hBridge1 : q11EdgeS004G025082F04LogP3 = N3.frac (35158112735922434027392966609779398762954280162725230284626615248609) (600505508054562974936511497425921883438143383020416196636760278876727009) := rfl
  have hBridge2 : q11EdgeS004G025082F04LogP2 = N3.frac (1073207509620613732231137725088461721556503361) (711778168860363577394964733425747287358848125761) := rfl
  have hBridge3 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt4 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge8 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge10 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge9.trans hBridge8
  have hInt11 : (711778168860363577394964733425747287358848125761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (600505508054562974936511497425921883438143383020416196636760278876727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1073207509620613732231137725088461721556503361 : Int) * (32759845995068623524769 : Int) * (600505508054562974936511497425921883438143383020416196636760278876727009 : Int) = (35158112735922434027392966609779398762954280162725230284626615248609 : Int) * 711778168860363577394964733425747287358848125761 * 843669466592434870129569 := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogP2 * (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (35158112735922434027392966609779398762954280162725230284626615248609) (600505508054562974936511497425921883438143383020416196636760278876727009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (600505508054562974936511497425921883438143383020416196636760278876727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (600505508054562974936511497425921883438143383020416196636760278876727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35158112735922434027392966609779398762954280162725230284626615248609 : Int) * 600505508054562974936511497425921883438143383020416196636760278876727009 = (35158112735922434027392966609779398762954280162725230284626615248609 : Int) * 600505508054562974936511497425921883438143383020416196636760278876727009 := rfl
  have hBridge19 : (q11EdgeS004G025082F04LogP2 * (q11EdgeS004G025082F04LogY ^ 2)) = q11EdgeS004G025082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 2 q11EdgeS004G025082F04LogP2 q11EdgeS004G025082F04LogP3 q11EdgeS004G025082F04LogP2_exact hBridge19
theorem q11EdgeS004G025082F04LogP4_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F04LogP4 := by
  have hBridge1 : q11EdgeS004G025082F04LogP4 = N3.frac (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321) (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121) := rfl
  have hBridge2 : q11EdgeS004G025082F04LogP3 = N3.frac (35158112735922434027392966609779398762954280162725230284626615248609) (600505508054562974936511497425921883438143383020416196636760278876727009) := rfl
  have hBridge3 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt4 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge8 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge10 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge9.trans hBridge8
  have hInt11 : (600505508054562974936511497425921883438143383020416196636760278876727009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35158112735922434027392966609779398762954280162725230284626615248609 : Int) * (32759845995068623524769 : Int) * (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 : Int) = (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321 : Int) * 600505508054562974936511497425921883438143383020416196636760278876727009 * 843669466592434870129569 := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogP3 * (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321) (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321 : Int) * 506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 = (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321 : Int) * 506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 := rfl
  have hBridge19 : (q11EdgeS004G025082F04LogP3 * (q11EdgeS004G025082F04LogY ^ 2)) = q11EdgeS004G025082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 3 q11EdgeS004G025082F04LogP3 q11EdgeS004G025082F04LogP4 q11EdgeS004G025082F04LogP3_exact hBridge19
theorem q11EdgeS004G025082F04LogP5_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F04LogP5 := by
  have hBridge1 : q11EdgeS004G025082F04LogP5 = N3.frac (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849) (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849) := rfl
  have hBridge2 : q11EdgeS004G025082F04LogP4 = N3.frac (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321) (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121) := rfl
  have hBridge3 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt4 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge8 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge10 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge9.trans hBridge8
  have hInt11 : (506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1151774358706079716623106064990091934066718315885597604629639271813527781422384552804296321 : Int) * (32759845995068623524769 : Int) * (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 : Int) = (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849 : Int) * 506628161666212246604453906072635007288552895839078900390543817244905174730333098176182471829121 * 843669466592434870129569 := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogP4 * (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849) (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849 : Int) * 427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 = (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849 : Int) * 427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 := rfl
  have hBridge19 : (q11EdgeS004G025082F04LogP4 * (q11EdgeS004G025082F04LogY ^ 2)) = q11EdgeS004G025082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 4 q11EdgeS004G025082F04LogP4 q11EdgeS004G025082F04LogP5 q11EdgeS004G025082F04LogP4_exact hBridge19
theorem q11EdgeS004G025082F04LogP6_exact : (q11EdgeS004G025082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F04LogP6 := by
  have hBridge1 : q11EdgeS004G025082F04LogP6 = N3.frac (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881) (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081) := rfl
  have hBridge2 : q11EdgeS004G025082F04LogP5 = N3.frac (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849) (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849) := rfl
  have hBridge3 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hInt4 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge8 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge10 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge9.trans hBridge8
  have hInt11 : (427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37731950612280097802999161899850447181005947781034954125456602830406783596692170742793401474715493011993759074849 : Int) * (32759845995068623524769 : Int) * (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 : Int) = (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881 : Int) * 427426710913639145496144680146361179657465748801677450418276053178199129628868346150722732585972986311339748541697378849 * 843669466592434870129569 := rfl
  have hBridge15 : (q11EdgeS004G025082F04LogP5 * (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881) (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881 : Int) * 360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 = (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881 : Int) * 360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 := rfl
  have hBridge19 : (q11EdgeS004G025082F04LogP5 * (q11EdgeS004G025082F04LogY ^ 2)) = q11EdgeS004G025082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04LogY ^ 2) 5 q11EdgeS004G025082F04LogP5 q11EdgeS004G025082F04LogP6 q11EdgeS004G025082F04LogP5_exact hBridge19
def q11EdgeS004G025082F04LogPositive : QI := ⟨((258354459679 : Rat) / 68719476736), ((4133671357957 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F04LogPositive_exact : logPos q11EdgeS004G025082F04LogArgument q11EdgeS004G025082F04LogK = q11EdgeS004G025082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082F04LogArgument q11EdgeS004G025082F04LogK q11EdgeS004G025082F04LogDown q11EdgeS004G025082F04LogUp q11EdgeS004G025082F04LogY q11EdgeS004G025082F04LogH0 q11EdgeS004G025082F04LogP6 q11EdgeS004G025082F04LogPositive
    q11EdgeS004G025082F04LogDown_exact q11EdgeS004G025082F04LogUp_exact q11EdgeS004G025082F04LogY_exact q11EdgeS004G025082F04LogH0_exact q11EdgeS004G025082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F04LogDown = N3.frac (368759001775) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082F04LogUp = N3.frac (737518003551) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F04LogY = N3.frac (-180996812113) (918514815663) := rfl
  have hBridge7 : q11EdgeS004G025082F04LogH0 = N3.frac (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796) (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955) := rfl
  have hBridge8 : q11EdgeS004G025082F04LogP6 = N3.frac (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881) (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (368759001775 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 368759001774 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (918514815663 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918514815662 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-180996812113 : Int) * 1 < (0 : Int) * 918514815663 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180996812112 rfl
  have hBridge16 : q11EdgeS004G025082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082F04LogY) = N3.frac (180996812113) (918514815663) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-180996812113) (918514815663))
  have hInt18 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-180996812113 : Int) * (55580094339298569155043065425443999055878150851221239014179484135132057711308362362063558005286514108287324671352168145796 : Int) * (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) = (-10059819892352837993565066879232653906720127057840361614444509432865761352016752457852138687247120254790404639760157851539822202826948 : Int) * 918514815663 * 54853094567250357005338567285449684722708104429548606137012093491202221635704771089342750681866533243288601062851163618955 := rfl
  have hBridge22 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0) = N3.frac (-10059819892352837993565066879232653906720127057840361614444509432865761352016752457852138687247120254790404639760157851539822202826948) (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-10059819892352837993565066879232653906720127057840361614444509432865761352016752457852138687247120254790404639760157851539822202826948 : Int) * (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) = (-20119639784705675987130133758465307813440254115680723228889018865731522704033504915704277374494240509580809279520315703079644405653896 : Int) * 1 * 50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) = N3.frac (-20119639784705675987130133758465307813440254115680723228889018865731522704033504915704277374494240509580809279520315703079644405653896) (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (331222748319543837879518293044340514671160347880476711532208772224213543922182542541502453409128048767872827546003006047475183486317771628709867605377086703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (180996812113 : Int) * (1236092891151831259277214880960322118650757366745238566745736390542890383748694720376649816499321897627764134955123518019701318876434881 : Int) * (331222748319543837879518293044340514671160347880476711532208772224213543922182542541502453409128048767872827546003006047475183486317771628709867605377086703 : Int) = (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * 918514815663 * 360606865203868797967459327253110207811235227710102591606441050152406227297637233911321253240669893679731979104050383663642680730547252310086081 := rfl
  have hBridge32 : ((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) = N3.frac (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553) (331222748319543837879518293044340514671160347880476711532208772224213543922182542541502453409128048767872827546003006047475183486317771628709867605377086703) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (918514815663 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-180996812113 : Int) * (-180996812113 : Int) * (843669466592434870129569 : Int) = (32759845995068623524769 : Int) * 918514815663 * 918514815663 := rfl
  have hBridge37 : (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) = N3.frac (32759845995068623524769) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082F04LogY ^ 2) = (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogY) := pow_two q11EdgeS004G025082F04LogY
  have hBridge39 : (q11EdgeS004G025082F04LogY ^ 2) = N3.frac (32759845995068623524769) (843669466592434870129569) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 843669466592434870129569 - (32759845995068623524769 : Int) * 1) * (843669466592434870129569 : Int) = (810909620597366246604800 : Int) * 1 * 843669466592434870129569 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2)) = N3.frac (810909620597366246604800) (843669466592434870129569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (331222748319543837879518293044340514671160347880476711532208772224213543922182542541502453409128048767872827546003006047475183486317771628709867605377086703 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (843669466592434870129569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (318361305948234806874321019051014287987399152712115637195068934422183293031663616627539337730004588039486572548719978804888705192509943493221256881871257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (810909620597366246604800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * 843669466592434870129569 * (318361305948234806874321019051014287987399152712115637195068934422183293031663616627539337730004588039486572548719978804888705192509943493221256881871257600 : Int) = (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * 331222748319543837879518293044340514671160347880476711532208772224213543922182542541502453409128048767872827546003006047475183486317771628709867605377086703 * (810909620597366246604800 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))) = N3.frac (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553) (318361305948234806874321019051014287987399152712115637195068934422183293031663616627539337730004588039486572548719978804888705192509943493221256881871257600) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (318361305948234806874321019051014287987399152712115637195068934422183293031663616627539337730004588039486572548719978804888705192509943493221256881871257600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * (159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 : Int) = (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * 1 * 318361305948234806874321019051014287987399152712115637195068934422183293031663616627539337730004588039486572548719978804888705192509943493221256881871257600 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2)))) = N3.frac (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553) (159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS004G025082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS004G025082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G025082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((737518003551 : Int) * 549755813888 - (368759001775 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G025082F04LogUp - q11EdgeS004G025082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (737518003550 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (368759001775 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (737518003550 : Int) = (1 : Int) * 1099511627776 * (368759001775 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082F04LogUp - q11EdgeS004G025082F04LogDown) / q11EdgeS004G025082F04LogDown) = N3.frac (1) (737518003550) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-20119639784705675987130133758465307813440254115680723228889018865731522704033504915704277374494240509580809279520315703079644405653896 : Int) * 159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 - (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * 50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165) * (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) = (-4894562856538529771938885422850587158105476602194724989434013509469232405032654198867979378074181073510450744078153923762290884762803030786078989912179233821 : Int) * 50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 * 159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) = N3.frac (-4894562856538529771938885422850587158105476602194724989434013509469232405032654198867979378074181073510450744078153923762290884762803030786078989912179233821) (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4894562856538529771938885422850587158105476602194724989434013509469232405032654198867979378074181073510450744078153923762290884762803030786078989912179233821 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600) * (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 : Int) = (878915671483633515661494760783644551066732967233682397847271447490600345283024317067458394733480306062324699261606080512000542096289701907099283801372499289375589362272279 : Int) * 12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogK : Rat) * L2.lo)) = N3.frac (878915671483633515661494760783644551066732967233682397847271447490600345283024317067458394733480306062324699261606080512000542096289701907099283801372499289375589362272279) (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-20119639784705675987130133758465307813440254115680723228889018865731522704033504915704277374494240509580809279520315703079644405653896 : Int) * 159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 + (223728872774022962591278249991103083517389224173938579202639459322918320855316966913007559429323692896839045546752467077719449445056384419636513553 : Int) * 50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165) * (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) = (-4894562822084283364739349183793736659475601740516784466647472312262755669303232787149166473471016921394602037964940909562410954794007816247395789288156146659 : Int) * 50383380044983068421529494837099339465139701810262991736236253574673330717975438156217268346380006338728090937153882428669503797692165 * 159180652974117403437160509525507143993699576356057818597534467211091646515831808313769668865002294019743286274359989402444352596254971746610628440935628800 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) = N3.frac (-4894562822084283364739349183793736659475601740516784466647472312262755669303232787149166473471016921394602037964940909562410954794007816247395789288156146659) (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (737518003550 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4894562822084283364739349183793736659475601740516784466647472312262755669303232787149166473471016921394602037964940909562410954794007816247395789288156146659 : Int) * 737518003550 + (1 : Int) * 12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600) * (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) = (-4894562822067664231077514332894982136138021515709925421424078657478787441419754895361613446433918140726327493794974073173680849218284457148236571448762674147 : Int) * 12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 * 737518003550 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogUp - q11EdgeS004G025082F04LogDown) / q11EdgeS004G025082F04LogDown)) = N3.frac (-4894562822067664231077514332894982136138021515709925421424078657478787441419754895361613446433918140726327493794974073173680849218284457148236571448762674147) (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4894562822067664231077514332894982136138021515709925421424078657478787441419754895361613446433918140726327493794974073173680849218284457148236571448762674147 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600) * (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 : Int) = (878915672141113098275151997867645086313685467422234946609307276200525876208869658318028506434121503805265312765993190467325314622139480821393940733495423266673069189003241 : Int) * 12256910279007040064661359233464050087514867379416452032010153975254056781719049240160264502605176639520233043125719183988215149911632824489018389952043417600 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogUp - q11EdgeS004G025082F04LogDown) / q11EdgeS004G025082F04LogDown)) + ((q11EdgeS004G025082F04LogK : Rat) * L2.hi)) = N3.frac (878915672141113098275151997867645086313685467422234946609307276200525876208869658318028506434121503805265312765993190467325314622139480821393940733495423266673069189003241) (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4133671354864 : Int) * 233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 ≤ (878915671483633515661494760783644551066732967233682397847271447490600345283024317067458394733480306062324699261606080512000542096289701907099283801372499289375589362272279 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54922529649264491465855953954573443270355808872438821117129514139093084451644058982083250684427921432987080799676541807836603487363481727932444816229522351343245411221504 rfl
  have hInt115 : (878915671483633515661494760783644551066732967233682397847271447490600345283024317067458394733480306062324699261606080512000542096289701907099283801372499289375589362272279 : Int) * 1099511627776 < ((4133671354864 : Int)+1) * 233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178859480982431066408086597342882346057549223846533423756111032569091287147916664134987223989895668645752715707695726563520649585597044251853825133722477648656754588778495 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogK : Rat) * L2.lo))) = N3.frac (4133671354864) 1099511627776 := root129_rdn_cert (4133671354864 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4133671357957 : Int)-1) * 233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 < (878915672141113098275151997867645086313685467422234946609307276200525876208869658318028506434121503805265312765993190467325314622139480821393940733495423266673069189003241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107391765473936819987667497653278467056354452469885369540693728450255605850431184986322510942818565078295264216058016205223553599257390566744245167697636022825710849622015 rfl
  have hInt119 : (878915672141113098275151997867645086313685467422234946609307276200525876208869658318028506434121503805265312765993190467325314622139480821393940733495423266673069189003241 : Int) * 1099511627776 ≤ (4133671357957 : Int) * 233782010631695557873942551297455789327905032718972244873240546708184371599560723117070474674323590078739796507372268371357253072960525979786269949952000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126390245157758737886275053644177322271550580249086875332546818257928765749129538130747963731505025000444532291314252166133699473703135413042024782254363977174289150377984 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogUp - q11EdgeS004G025082F04LogDown) / q11EdgeS004G025082F04LogDown)) + ((q11EdgeS004G025082F04LogK : Rat) * L2.hi))) = N3.frac (4133671357957) 1099511627776 := root129_rup_cert (4133671357957 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082F04LogPositive.lo = N3.frac (258354459679) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G025082F04LogPositive.hi = N3.frac (4133671357957) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4133671354864 : Int) * 68719476736 = (258354459679 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogK : Rat) * L2.lo))) = q11EdgeS004G025082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4133671357957 : Int) * 1099511627776 = (4133671357957 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082F04LogY * q11EdgeS004G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082F04LogY) * q11EdgeS004G025082F04LogP6) / ((1 : Rat) - (q11EdgeS004G025082F04LogY ^ 2))))) + ((q11EdgeS004G025082F04LogUp - q11EdgeS004G025082F04LogDown) / q11EdgeS004G025082F04LogDown)) + ((q11EdgeS004G025082F04LogK : Rat) * L2.hi))) = q11EdgeS004G025082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082F04LogValue : QI := ⟨((258354459679 : Rat) / 68719476736), ((4133671357957 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082F04LogValue_exact : logI q11EdgeS004G025082F04LogArgument = q11EdgeS004G025082F04LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082F04LogArgument q11EdgeS004G025082F04LogK q11EdgeS004G025082F04LogPositive q11EdgeS004G025082F04LogValue q11EdgeS004G025082F04LogK_exact q11EdgeS004G025082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F04LogArgument = N3.frac (1519929834962823875688773139217036956315870281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (1519929834962823875688773139217036956315870281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1519929834962823875688773139217036956315870280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F04LogPositive.lo = N3.frac (258354459679) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G025082F04LogPositive.hi = N3.frac (4133671357957) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082F04LogValue.lo = N3.frac (258354459679) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G025082F04LogValue.hi = N3.frac (4133671357957) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (258354459679 : Int) * 68719476736 = (258354459679 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G025082F04LogPositive.lo = q11EdgeS004G025082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4133671357957 : Int) * 1099511627776 = (4133671357957 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082F04LogPositive.hi = q11EdgeS004G025082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082F04AtanMagnitude : Rat := ((398612449333618033597 : Rat) / 51459815150000000000)
def q11EdgeS004G025082F04AtanReduced : Rat := ((51459815150000000000 : Rat) / 398612449333618033597)
def q11EdgeS004G025082F04AtanRatio : Rat := ((-192773188733618033597 : Rat) / 1645909612484472134388)
def q11EdgeS004G025082F04AtanDown : Rat := ((-64388822123 : Rat) / 549755813888)
def q11EdgeS004G025082F04AtanUp : Rat := ((-128777644245 : Rat) / 1099511627776)
def q11EdgeS004G025082F04AtanIndex : Nat := 1
theorem q11EdgeS004G025082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082F04AtanArgument = q11EdgeS004G025082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082F04AtanArgument = N3.frac (398612449333618033597) (51459815150000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51459815150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51459815149999999999 rfl
  have hInt5 : (0 : Int) * 51459815150000000000 ≤ (398612449333618033597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398612449333618033597 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G025082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082F04AtanMagnitude = N3.frac (398612449333618033597) (51459815150000000000) := rfl
  have hInt8 : (51459815150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (51459815150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (398612449333618033597 : Int) * 51459815150000000000 = (398612449333618033597 : Int) * 51459815150000000000 := rfl
  have hBridge11 : q11EdgeS004G025082F04AtanArgument = q11EdgeS004G025082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082F04AtanMagnitude = q11EdgeS004G025082F04AtanReduced := by
  have hBridge1 : q11EdgeS004G025082F04AtanMagnitude = N3.frac (398612449333618033597) (51459815150000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (51459815150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51459815149999999999 rfl
  have hInt5 : (1 : Int) * 51459815150000000000 < (398612449333618033597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347152634183618033596 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (51459815150000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 51459815150000000000 * (398612449333618033597 : Int) = (51459815150000000000 : Int) * 1 * (398612449333618033597 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G025082F04AtanMagnitude) = N3.frac (51459815150000000000) (398612449333618033597) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G025082F04AtanReduced = N3.frac (51459815150000000000) (398612449333618033597) := rfl
  have hInt14 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (51459815150000000000 : Int) * 398612449333618033597 = (51459815150000000000 : Int) * 398612449333618033597 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G025082F04AtanMagnitude) = q11EdgeS004G025082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G025082F04AtanIndex_exact : atIdx q11EdgeS004G025082F04AtanReduced = q11EdgeS004G025082F04AtanIndex := by
  have hBridge1 : q11EdgeS004G025082F04AtanReduced = N3.frac (51459815150000000000) (398612449333618033597) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (398612449333618033597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398612449333618033596 rfl
  have hInt12 : (1 : Int) * 398612449333618033597 ≤ (51459815150000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13066071866381966403 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G025082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (398612449333618033597 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 398612449333618033596 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (51459815150000000000 : Int) * 8 < (3 : Int) * 398612449333618033597 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784158826800854100790 rfl
  have hBridge25 : q11EdgeS004G025082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G025082F04AtanIndex]
theorem q11EdgeS004G025082F04AtanRatio_exact : (q11EdgeS004G025082F04AtanReduced - (q11EdgeS004G025082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082F04AtanReduced * ((q11EdgeS004G025082F04AtanIndex : Rat) / 4)) = q11EdgeS004G025082F04AtanRatio := by
  have hBridge1 : q11EdgeS004G025082F04AtanReduced = N3.frac (51459815150000000000) (398612449333618033597) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G025082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G025082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G025082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1594449797334472134388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((51459815150000000000 : Int) * 4 - (1 : Int) * 398612449333618033597) * (1594449797334472134388 : Int) = (-192773188733618033597 : Int) * 398612449333618033597 * 4 := rfl
  have hBridge16 : (q11EdgeS004G025082F04AtanReduced - ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-192773188733618033597) (1594449797334472134388) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (51459815150000000000 : Int) * (1 : Int) * (398612449333618033597 : Int) = (12864953787500000000 : Int) * 398612449333618033597 * 4 := rfl
  have hBridge22 : (q11EdgeS004G025082F04AtanReduced * ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (12864953787500000000) (398612449333618033597) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 398612449333618033597 + (12864953787500000000 : Int) * 1) * (398612449333618033597 : Int) = (411477403121118033597 : Int) * 1 * 398612449333618033597 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082F04AtanReduced * ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (411477403121118033597) (398612449333618033597) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1594449797334472134388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (398612449333618033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1645909612484472134388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (411477403121118033597 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-192773188733618033597 : Int) * 398612449333618033597 * (1645909612484472134388 : Int) = (-192773188733618033597 : Int) * 1594449797334472134388 * (411477403121118033597 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082F04AtanReduced - ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F04AtanReduced * ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-192773188733618033597) (1645909612484472134388) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082F04AtanRatio = N3.frac (-192773188733618033597) (1645909612484472134388) := rfl
  have hInt35 : (1645909612484472134388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1645909612484472134388 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-192773188733618033597 : Int) * 1645909612484472134388 = (-192773188733618033597 : Int) * 1645909612484472134388 := rfl
  have hBridge38 : ((q11EdgeS004G025082F04AtanReduced - ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082F04AtanReduced * ((q11EdgeS004G025082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082F04AtanDown_exact : rdn q11EdgeS004G025082F04AtanRatio = q11EdgeS004G025082F04AtanDown := by
  have hBridge1 : q11EdgeS004G025082F04AtanRatio = N3.frac (-192773188733618033597) (1645909612484472134388) := rfl
  have hInt2 : 0 < (1645909612484472134388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-128777644246 : Int) * 1645909612484472134388 ≤ (-192773188733618033597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1526644547252440541176 rfl
  have hInt4 : (-192773188733618033597 : Int) * 1099511627776 < ((-128777644246 : Int)+1) * 1645909612484472134388 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 119265065232031593211 rfl
  have hBridge5 : (rdn q11EdgeS004G025082F04AtanRatio) = N3.frac (-128777644246) 1099511627776 := root129_rdn_cert (-128777644246 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128777644246 : Int) * 549755813888 = (-64388822123 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082F04AtanRatio) = q11EdgeS004G025082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082F04AtanUp_exact : rup q11EdgeS004G025082F04AtanRatio = q11EdgeS004G025082F04AtanUp := by
  have hBridge1 : q11EdgeS004G025082F04AtanRatio = N3.frac (-192773188733618033597) (1645909612484472134388) := rfl
  have hInt2 : 0 < (1645909612484472134388 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-128777644245 : Int)-1) * 1645909612484472134388 < (-192773188733618033597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1526644547252440541175 rfl
  have hInt4 : (-192773188733618033597 : Int) * 1099511627776 ≤ (-128777644245 : Int) * 1645909612484472134388 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 119265065232031593212 rfl
  have hBridge5 : (rup q11EdgeS004G025082F04AtanRatio) = N3.frac (-128777644245) 1099511627776 := root129_rup_cert (-128777644245 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082F04AtanUp = N3.frac (-128777644245) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-128777644245 : Int) * 1099511627776 = (-128777644245 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082F04AtanRatio) = q11EdgeS004G025082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082F04AtanH0 : Rat := ((8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G025082F04AtanH1 : Rat := ((9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G025082F04AtanH2 : Rat := ((18946159832899739784341589774831005984991813448552262440788067645384444237 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G025082F04AtanH3 : Rat := ((8947641144294015678193366147218299590080942628495 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G025082F04AtanH4 : Rat := ((3287232720210744222397823 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G025082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082F04AtanP1 : Rat := ((4145920414387334227129 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G025082F04AtanP2 : Rat := ((17188656082433645154740095226317619759582641 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G025082F04AtanP3 : Rat := ((71262800148044671066544770522531660204497041032186215043339667689 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G025082F04AtanP4 : Rat := ((295449897920183145577094386002436603821957159103678567475945071024821066669346508534881 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G025082F04AtanP5 : Rat := ((1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G025082F04AtanP6 : Rat := ((5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G025082F04AtanH6_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 6 0 = q11EdgeS004G025082F04AtanH6 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082F04AtanH5_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 5 1 = q11EdgeS004G025082F04AtanH5 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4145920414387334227129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH6)) = q11EdgeS004G025082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F04AtanDown ^ 2) 5 0 q11EdgeS004G025082F04AtanH6 q11EdgeS004G025082F04AtanH5 q11EdgeS004G025082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_caedf381d4dce3c4 : q11EdgeS004G025082F04AtanH4 = N3.frac (3287232720210744222397823) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanH4_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 4 2 = q11EdgeS004G025082F04AtanH4 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH4 = N3.frac (3287232720210744222397823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_caedf381d4dce3c4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4145920414387334227129 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-4145920414387334227129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH5) = N3.frac (-4145920414387334227129) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-4145920414387334227129 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3287232720210744222397823 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH5)) = N3.frac (3287232720210744222397823) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3287232720210744222397823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3287232720210744222397823 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH5)) = q11EdgeS004G025082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F04AtanDown ^ 2) 4 1 q11EdgeS004G025082F04AtanH5 q11EdgeS004G025082F04AtanH4 q11EdgeS004G025082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_64b22baf19d02ed2 : q11EdgeS004G025082F04AtanH3 = N3.frac (8947641144294015678193366147218299590080942628495) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanH3_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 3 3 = q11EdgeS004G025082F04AtanH3 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH3 = N3.frac (8947641144294015678193366147218299590080942628495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_64b22baf19d02ed2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F04AtanH4 = N3.frac (3287232720210744222397823) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_caedf381d4dce3c4
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4145920414387334227129 : Int) * (3287232720210744222397823 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-13628605241563732598847679316243084862877140167 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH4) = N3.frac (-13628605241563732598847679316243084862877140167) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-13628605241563732598847679316243084862877140167 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (8947641144294015678193366147218299590080942628495 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH4)) = N3.frac (8947641144294015678193366147218299590080942628495) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8947641144294015678193366147218299590080942628495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (8947641144294015678193366147218299590080942628495 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH4)) = q11EdgeS004G025082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F04AtanDown ^ 2) 3 2 q11EdgeS004G025082F04AtanH4 q11EdgeS004G025082F04AtanH3 q11EdgeS004G025082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ffcc923953098922 : q11EdgeS004G025082F04AtanH2 = N3.frac (18946159832899739784341589774831005984991813448552262440788067645384444237) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanH2_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 2 4 = q11EdgeS004G025082F04AtanH2 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH2 = N3.frac (18946159832899739784341589774831005984991813448552262440788067645384444237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffcc923953098922
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F04AtanH3 = N3.frac (8947641144294015678193366147218299590080942628495) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_64b22baf19d02ed2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4145920414387334227129 : Int) * (8947641144294015678193366147218299590080942628495 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-37096208080740606885510695080181713840532124460809818024489900597440855 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH3) = N3.frac (-37096208080740606885510695080181713840532124460809818024489900597440855) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-37096208080740606885510695080181713840532124460809818024489900597440855 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (18946159832899739784341589774831005984991813448552262440788067645384444237 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH3)) = N3.frac (18946159832899739784341589774831005984991813448552262440788067645384444237) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (18946159832899739784341589774831005984991813448552262440788067645384444237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (18946159832899739784341589774831005984991813448552262440788067645384444237 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH3)) = q11EdgeS004G025082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F04AtanDown ^ 2) 2 3 q11EdgeS004G025082F04AtanH3 q11EdgeS004G025082F04AtanH2 q11EdgeS004G025082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a413db5bc9c5e39a : q11EdgeS004G025082F04AtanH1 = N3.frac (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanH1_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 1 5 = q11EdgeS004G025082F04AtanH1 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH1 = N3.frac (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a413db5bc9c5e39a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F04AtanH2 = N3.frac (18946159832899739784341589774831005984991813448552262440788067645384444237) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_ffcc923953098922
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4145920414387334227129 : Int) * (18946159832899739784341589774831005984991813448552262440788067645384444237 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-78549270825464356163128479092998693924899073839014941034635854675079301547333308670617593105573 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH2) = N3.frac (-78549270825464356163128479092998693924899073839014941034635854675079301547333308670617593105573) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-78549270825464356163128479092998693924899073839014941034635854675079301547333308670617593105573 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH2)) = N3.frac (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH2)) = q11EdgeS004G025082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F04AtanDown ^ 2) 1 4 q11EdgeS004G025082F04AtanH2 q11EdgeS004G025082F04AtanH1 q11EdgeS004G025082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_87cf139a44443fe0 : q11EdgeS004G025082F04AtanH0 = N3.frac (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanH0_exact : hsum (-q11EdgeS004G025082F04AtanDown ^ 2) 0 6 = q11EdgeS004G025082F04AtanH0 := by
  have hBridge1 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge8 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (-4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082F04AtanH0 = N3.frac (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87cf139a44443fe0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082F04AtanH1 = N3.frac (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_a413db5bc9c5e39a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4145920414387334227129 : Int) * (9558423488895829179642535859289160260630271720387289548374868274366576101877041047878293385065307 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-39628463071972625089980008350642408781016038816799210227973682893032259841075527874765073193092766068036881878036113603 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH1) = N3.frac (-39628463071972625089980008350642408781016038816799210227973682893032259841075527874765073193092766068036881878036113603) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-39628463071972625089980008350642408781016038816799210227973682893032259841075527874765073193092766068036881878036113603 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH1)) = N3.frac (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082F04AtanDown ^ 2)) * q11EdgeS004G025082F04AtanH1)) = q11EdgeS004G025082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082F04AtanDown ^ 2) 0 5 q11EdgeS004G025082F04AtanH1 q11EdgeS004G025082F04AtanH0 q11EdgeS004G025082F04AtanH1_exact hBridge33
theorem q11EdgeS004G025082F04AtanP0_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082F04AtanP0 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6cc5e75d7de78d91 : q11EdgeS004G025082F04AtanP1 = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanP1_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082F04AtanP1 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP1 = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cc5e75d7de78d91
  have hBridge2 : q11EdgeS004G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge10 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4145920414387334227129 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04AtanP0 * (q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4145920414387334227129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (4145920414387334227129 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F04AtanP0 * (q11EdgeS004G025082F04AtanDown ^ 2)) = q11EdgeS004G025082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04AtanDown ^ 2) 0 q11EdgeS004G025082F04AtanP0 q11EdgeS004G025082F04AtanP1 q11EdgeS004G025082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8c0f108f60f13d94 : q11EdgeS004G025082F04AtanP2 = N3.frac (17188656082433645154740095226317619759582641) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanP2_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082F04AtanP2 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP2 = N3.frac (17188656082433645154740095226317619759582641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c0f108f60f13d94
  have hBridge2 : q11EdgeS004G025082F04AtanP1 = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_6cc5e75d7de78d91
  have hBridge3 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge10 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4145920414387334227129 : Int) * (4145920414387334227129 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (17188656082433645154740095226317619759582641 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04AtanP1 * (q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (17188656082433645154740095226317619759582641) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17188656082433645154740095226317619759582641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (17188656082433645154740095226317619759582641 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F04AtanP1 * (q11EdgeS004G025082F04AtanDown ^ 2)) = q11EdgeS004G025082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04AtanDown ^ 2) 1 q11EdgeS004G025082F04AtanP1 q11EdgeS004G025082F04AtanP2 q11EdgeS004G025082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_66f276880c278e11 : q11EdgeS004G025082F04AtanP3 = N3.frac (71262800148044671066544770522531660204497041032186215043339667689) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanP3_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082F04AtanP3 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP3 = N3.frac (71262800148044671066544770522531660204497041032186215043339667689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66f276880c278e11
  have hBridge2 : q11EdgeS004G025082F04AtanP2 = N3.frac (17188656082433645154740095226317619759582641) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_8c0f108f60f13d94
  have hBridge3 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge10 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17188656082433645154740095226317619759582641 : Int) * (4145920414387334227129 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (71262800148044671066544770522531660204497041032186215043339667689 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04AtanP2 * (q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (71262800148044671066544770522531660204497041032186215043339667689) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71262800148044671066544770522531660204497041032186215043339667689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (71262800148044671066544770522531660204497041032186215043339667689 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F04AtanP2 * (q11EdgeS004G025082F04AtanDown ^ 2)) = q11EdgeS004G025082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04AtanDown ^ 2) 2 q11EdgeS004G025082F04AtanP2 q11EdgeS004G025082F04AtanP3 q11EdgeS004G025082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_42b4a1eb31e89424 : q11EdgeS004G025082F04AtanP4 = N3.frac (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanP4_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082F04AtanP4 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP4 = N3.frac (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_42b4a1eb31e89424
  have hBridge2 : q11EdgeS004G025082F04AtanP3 = N3.frac (71262800148044671066544770522531660204497041032186215043339667689) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_66f276880c278e11
  have hBridge3 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge10 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71262800148044671066544770522531660204497041032186215043339667689 : Int) * (4145920414387334227129 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04AtanP3 * (q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F04AtanP3 * (q11EdgeS004G025082F04AtanDown ^ 2)) = q11EdgeS004G025082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04AtanDown ^ 2) 3 q11EdgeS004G025082F04AtanP3 q11EdgeS004G025082F04AtanP4 q11EdgeS004G025082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e51d8ef58dd81064 : q11EdgeS004G025082F04AtanP5 = N3.frac (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanP5_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082F04AtanP5 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP5 = N3.frac (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e51d8ef58dd81064
  have hBridge2 : q11EdgeS004G025082F04AtanP4 = N3.frac (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_42b4a1eb31e89424
  have hBridge3 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge10 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (295449897920183145577094386002436603821957159103678567475945071024821066669346508534881 : Int) * (4145920414387334227129 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04AtanP4 * (q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F04AtanP4 * (q11EdgeS004G025082F04AtanDown ^ 2)) = q11EdgeS004G025082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04AtanDown ^ 2) 4 q11EdgeS004G025082F04AtanP4 q11EdgeS004G025082F04AtanP5 q11EdgeS004G025082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f3ac7b743c830a6 : q11EdgeS004G025082F04AtanP6 = N3.frac (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanP6_exact : (q11EdgeS004G025082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082F04AtanP6 := by
  have hBridge1 : q11EdgeS004G025082F04AtanP6 = N3.frac (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0f3ac7b743c830a6
  have hBridge2 : q11EdgeS004G025082F04AtanP5 = N3.frac (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_e51d8ef58dd81064
  have hBridge3 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-64388822123 : Int) * (-64388822123 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (4145920414387334227129 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082F04AtanDown ^ 2) = (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanDown) := pow_two q11EdgeS004G025082F04AtanDown
  have hBridge10 : (q11EdgeS004G025082F04AtanDown ^ 2) = N3.frac (4145920414387334227129) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1224911763215941303733065508954533718214021185213584259134368948218622621385954757608277081039586734272986649 : Int) * (4145920414387334227129 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082F04AtanP5 * (q11EdgeS004G025082F04AtanDown ^ 2)) = N3.frac (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082F04AtanP5 * (q11EdgeS004G025082F04AtanDown ^ 2)) = q11EdgeS004G025082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082F04AtanDown ^ 2) 5 q11EdgeS004G025082F04AtanP5 q11EdgeS004G025082F04AtanP6 q11EdgeS004G025082F04AtanP5_exact hBridge19
def q11EdgeS004G025082F04AtanSeries : QI := ⟨((-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387 : Rat) / (45045 * 2 ^ 507)), ((-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G025082F04AtanShifted : QI := ⟨((231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797 : Rat) / (4295825958251953125 * 2 ^ 507)), ((231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G025082F04AtanPositive : QI := ⟨((2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G025082F04AtanValue : QI := ⟨((396486384241 : Rat) / 274877906944), ((792972768483 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_0a8ab5c23d836b38 : q11EdgeS004G025082F04AtanSeries.lo = N3.frac (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88173fa19dabc457 : q11EdgeS004G025082F04AtanSeries.hi = N3.frac (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanSeries_exact : atser q11EdgeS004G025082F04AtanRatio = q11EdgeS004G025082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082F04AtanRatio q11EdgeS004G025082F04AtanDown q11EdgeS004G025082F04AtanUp q11EdgeS004G025082F04AtanH0 q11EdgeS004G025082F04AtanP6 q11EdgeS004G025082F04AtanSeries
    q11EdgeS004G025082F04AtanDown_exact q11EdgeS004G025082F04AtanUp_exact q11EdgeS004G025082F04AtanH0_exact q11EdgeS004G025082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F04AtanDown = N3.frac (-64388822123) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082F04AtanUp = N3.frac (-128777644245) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082F04AtanH0 = N3.frac (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_87cf139a44443fe0
  have hBridge7 : q11EdgeS004G025082F04AtanP6 = N3.frac (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0f3ac7b743c830a6
  have hInt8 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-64388822123 : Int) * 1 < (0 : Int) * 549755813888 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 64388822122 rfl
  have hBridge11 : q11EdgeS004G025082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-64388822123 : Int) * (8698160431040467085025019924257205388633466941801618242856239862432499000206145897312462611490186126437240941252403402557 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (-560064304791581642952512324907528130669797388960465190192822243962788168218648868513438378842329650455329894689194095533482636368511 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanH0) = N3.frac (-560064304791581642952512324907528130669797388960465190192822243962788168218648868513438378842329650455329894689194095533482636368511) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G025082F04AtanDown) = N3.frac (64388822123) (549755813888) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-64388822123) (549755813888))
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (64388822123 : Int) * (5078386684940155592479157976787576711627665399350472496040182413231027316085619616828022538504317519463721224411741065392950600721 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) = N3.frac (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) / (13 : Rat)) = N3.frac (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-560064304791581642952512324907528130669797388960465190192822243962788168218648868513438378842329650455329894689194095533482636368511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanH0) - (((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) / (13 : Rat))) = N3.frac (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-560064304791581642952512324907528130669797388960465190192822243962788168218648868513438378842329650455329894689194095533482636368511 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (326991336928423321344084179552191839841211013204539333283535127266005499559991058146178960713589419228262136270307360772321207327950464550683 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2200497645796813026224094142856320240156496793957529723198510976837766182819717431323446080613380256363475546397801310482733075270926301255924858360603661197 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanH0) + (((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) / (13 : Rat))) = N3.frac (-2200497645796813026224094142856320240156496793957529723198510976837766182819717431323446080613380256363475546397801310482733075270926301255924858360603661197) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-128777644245 : Int) * 549755813888 - (-64388822123 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge44 : (q11EdgeS004G025082F04AtanUp - q11EdgeS004G025082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-2200497645796813026224094142856320240156496793957529723198510976837766182819717431323446080613380256363475546397801310482733075270926301255924858360603661197 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanH0) + (((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F04AtanUp - q11EdgeS004G025082F04AtanDown)) = N3.frac (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G025082F04AtanSeries.lo = N3.frac (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a8ab5c23d836b38
  have hBridge53 : q11EdgeS004G025082F04AtanSeries.hi = N3.frac (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88173fa19dabc457
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanH0) - (((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) / (13 : Rat))) = q11EdgeS004G025082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G025082F04AtanDown * q11EdgeS004G025082F04AtanH0) + (((-q11EdgeS004G025082F04AtanDown) * q11EdgeS004G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS004G025082F04AtanUp - q11EdgeS004G025082F04AtanDown)) = q11EdgeS004G025082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_5b7a61d2ca74575f : q11EdgeS004G025082F04AtanShifted.lo = N3.frac (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_176577a2ff67a1d6 : q11EdgeS004G025082F04AtanShifted.hi = N3.frac (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanShifted_exact : atanS q11EdgeS004G025082F04AtanReduced = q11EdgeS004G025082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082F04AtanReduced q11EdgeS004G025082F04AtanRatio q11EdgeS004G025082F04AtanIndex q11EdgeS004G025082F04AtanSeries q11EdgeS004G025082F04AtanShifted
    q11EdgeS004G025082F04AtanIndex_exact q11EdgeS004G025082F04AtanRatio_exact q11EdgeS004G025082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G025082F04AtanSeries.lo = N3.frac (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0a8ab5c23d836b38
  have hBridge9 : q11EdgeS004G025082F04AtanSeries.hi = N3.frac (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_88173fa19dabc457
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2200497645799079076189008116473234743520793483407629315520018434417421081251670849435396818646333276561220721073053167087086305281078487222707555079939894387 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G025082F04AtanSeries.lo) = N3.frac (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (-2200497645779647600998388104030321210955320869123246812634992467866763897023046914969059320071593246059215903350817130293235545811902197976570178085747479437 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G025082F04AtanSeries.hi) = N3.frac (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G025082F04AtanShifted.lo = N3.frac (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b7a61d2ca74575f
  have hBridge21 : q11EdgeS004G025082F04AtanShifted.hi = N3.frac (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_176577a2ff67a1d6
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G025082F04AtanSeries.lo) = q11EdgeS004G025082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G025082F04AtanSeries.hi) = q11EdgeS004G025082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G025082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_724fdb203f450902 : q11EdgeS004G025082F04AtanPositive.lo = N3.frac (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e94113b776078174 : q11EdgeS004G025082F04AtanPositive.hi = N3.frac (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082F04AtanPositive_exact : atanP q11EdgeS004G025082F04AtanMagnitude = q11EdgeS004G025082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082F04AtanMagnitude q11EdgeS004G025082F04AtanReduced q11EdgeS004G025082F04AtanShifted q11EdgeS004G025082F04AtanPositive
    q11EdgeS004G025082F04AtanReduced_exact q11EdgeS004G025082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F04AtanMagnitude = N3.frac (398612449333618033597) (51459815150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51459815150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51459815149999999999 rfl
  have hInt7 : (1 : Int) * 51459815150000000000 < (398612449333618033597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 347152634183618033596 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G025082F04AtanShifted.lo = N3.frac (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5b7a61d2ca74575f
  have hBridge24 : q11EdgeS004G025082F04AtanShifted.hi = N3.frac (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_176577a2ff67a1d6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (231087482989154087759670974026430664373834793384681368750861598865466796506955341757399966264487710348662130857491634157556460133498306406735798276105218941023493404599299 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F04AtanShifted.hi) = N3.frac (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (231087482987300957874153168764277034073087197451039563191627435711108532851307463249464878357587641758008487777992003506071078789186884940272558036733306625873964998220797 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F04AtanShifted.lo) = N3.frac (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G025082F04AtanPositive.lo = N3.frac (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_724fdb203f450902
  have hBridge46 : q11EdgeS004G025082F04AtanPositive.hi = N3.frac (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e94113b776078174
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G025082F04AtanShifted.hi) = q11EdgeS004G025082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G025082F04AtanShifted.lo) = q11EdgeS004G025082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G025082F04AtanValue_exact : atanI q11EdgeS004G025082F04AtanArgument = q11EdgeS004G025082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082F04AtanArgument q11EdgeS004G025082F04AtanMagnitude q11EdgeS004G025082F04AtanPositive q11EdgeS004G025082F04AtanValue
    q11EdgeS004G025082F04AtanMagnitude_exact q11EdgeS004G025082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F04AtanArgument = N3.frac (398612449333618033597) (51459815150000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (51459815150000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 51459815149999999999 rfl
  have hInt7 : (0 : Int) * 51459815150000000000 ≤ (398612449333618033597 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 398612449333618033597 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G025082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082F04AtanPositive.lo = N3.frac (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_724fdb203f450902
  have hBridge10 : q11EdgeS004G025082F04AtanPositive.hi = N3.frac (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e94113b776078174
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1585945536964 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 349077365807099502516641995840948189618235845845252167369255359148605474189211146815332429391638620642722637966397416068787923349413535467856598205379751962030907857043456 rfl
  have hInt13 : (2596228554420574541387419922929794733200558860659743259897549329683436664697231871695799001960596194862113848878574417406192223394301021645889173889253050607741755586141181 : Int) * 1099511627776 < ((1585945536964 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1450847926339894034284433808524276466285067876859946238908513924004352861492534035371153182288297326120725734671858728933777888675847786920902966311996248037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G025082F04AtanPositive.lo) = N3.frac (1585945536964) 1099511627776 := root129_rdn_cert (1585945536964 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1585945536966 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 586689940461334497355748718401940256260035672398149297927669446011581781256669967966911315758882364479477592260090260310312413792567600720563786229199142237953751030693887 rfl
  have hInt17 : (2596228554422427671281937354652683331185311835615211188736300011451320920384268596619498881545904989363699920016473727791494846601803723837365243188751269534835081815106563 : Int) * 1099511627776 ≤ (1585945536966 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1213235351685659039445327085963284399643268050307049108350099837141376554425075214219574295921053582283970780378165884692253398232693721668195778288176857762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G025082F04AtanPositive.hi) = N3.frac (1585945536966) 1099511627776 := root129_rup_cert (1585945536966 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G025082F04AtanValue.lo = N3.frac (396486384241) (274877906944) := rfl
  have hBridge20 : q11EdgeS004G025082F04AtanValue.hi = N3.frac (792972768483) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1585945536964 : Int) * 274877906944 = (396486384241 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G025082F04AtanPositive.lo) = q11EdgeS004G025082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1585945536966 : Int) * 549755813888 = (792972768483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G025082F04AtanPositive.hi) = q11EdgeS004G025082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G025082F04 : EV := ⟨⟨((7616212751603 : Rat) / 1099511627776), ((7616212761655 : Rat) / 1099511627776)⟩, ⟨((258354459679 : Rat) / 137438953472), ((4133671357957 : Rat) / 2199023255552)⟩, ⟨((396486384241 : Rat) / 274877906944), ((792972768483 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G025082F04AtU_exact : edge q11EdgeS004G025082F04U q11EdgeS004G025082Y = q11EdgeS004G025082F04 := by
  refine q11Edge082_exact q11EdgeS004G025082F04U q11EdgeS004G025082Y q11EdgeS004G025082F04LogArgument q11EdgeS004G025082F04AtanArgument q11EdgeS004G025082F04LogValue q11EdgeS004G025082F04AtanValue q11EdgeS004G025082F04
    q11EdgeS004G025082F04LogArgument_exact q11EdgeS004G025082F04AtanArgument_exact q11EdgeS004G025082F04LogValue_exact q11EdgeS004G025082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082F04U = N3.frac (38665407585360949258909) (5950252330075164205000) := rfl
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
  have hInt18 : (0 : Int) * 5950252330075164205000 ≤ (38665407585360949258909 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 38665407585360949258909 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G025082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082F04LogValue.lo = N3.frac (258354459679) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G025082F04LogValue.hi = N3.frac (4133671357957) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (258354459679 : Int) * (137438953472 : Int) = (258354459679 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) = N3.frac (258354459679) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (4133671357957 : Int) * (2199023255552 : Int) = (4133671357957 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) = N3.frac (4133671357957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082F04AtanValue.lo = N3.frac (396486384241) (274877906944) := rfl
  have hBridge37 : q11EdgeS004G025082F04AtanValue.hi = N3.frac (792972768483) (549755813888) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((258354459679 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (120915506207 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) - (1 : Rat)) = N3.frac (120915506207) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (38665407585360949258909 : Int) * (120915506207 : Int) * (817796453139860079433754869760000 : Int) = (4675247330883896742451023239548163 : Int) * 5950252330075164205000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) - (1 : Rat))) = N3.frac (4675247330883896742451023239548163) (817796453139860079433754869760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2555613916062062748230483968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (396486384241 : Int) * (2555613916062062748230483968 : Int) = (3092347275196518915564921875 : Int) * 1190050466015032841 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.lo) = N3.frac (3092347275196518915564921875) (2555613916062062748230483968) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2555613916062062748230483968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (817796453139860079433754869760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((4675247330883896742451023239548163 : Int) * 2555613916062062748230483968 + (3092347275196518915564921875 : Int) * 817796453139860079433754869760000) * (817796453139860079433754869760000 : Int) = (5664798458946782795431798239548163 : Int) * 817796453139860079433754869760000 * 2555613916062062748230483968 := rfl
  have hBridge57 : ((q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.lo)) = N3.frac (5664798458946782795431798239548163) (817796453139860079433754869760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((4133671357957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1934648102405 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) - (1 : Rat)) = N3.frac (1934648102405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2616948650047552254188015583232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (38665407585360949258909 : Int) * (1934648102405 : Int) * (2616948650047552254188015583232000 : Int) = (14960791482746890708147557578115229 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) - (1 : Rat))) = N3.frac (14960791482746890708147557578115229) (2616948650047552254188015583232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (792972768483 : Int) * (5111227832124125496460967936 : Int) = (6184694550400837209363515625 : Int) * 1190050466015032841 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.hi) = N3.frac (6184694550400837209363515625) (5111227832124125496460967936) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2616948650047552254188015583232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (5111227832124125496460967936 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2616948650047552254188015583232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((14960791482746890708147557578115229 : Int) * 5111227832124125496460967936 + (6184694550400837209363515625 : Int) * 2616948650047552254188015583232000) * (2616948650047552254188015583232000 : Int) = (18127355092552119359341677578115229 : Int) * 2616948650047552254188015583232000 * 5111227832124125496460967936 := rfl
  have hBridge77 : ((q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.hi)) = N3.frac (18127355092552119359341677578115229) (2616948650047552254188015583232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (817796453139860079433754869760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7616212751603 : Int) * 817796453139860079433754869760000 ≤ (5664798458946782795431798239548163 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45877380955772383401382655295488 rfl
  have hInt80 : (5664798458946782795431798239548163 : Int) * 1099511627776 < ((7616212751603 : Int)+1) * 817796453139860079433754869760000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 771919072184087696032372214464511 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.lo))) = N3.frac (7616212751603) 1099511627776 := root129_rdn_cert (7616212751603 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2616948650047552254188015583232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7616212761655 : Int)-1) * 2616948650047552254188015583232000 < (18127355092552119359341677578115229 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 168738616231033154658616899272703 rfl
  have hInt84 : (18127355092552119359341677578115229 : Int) * 1099511627776 ≤ (7616212761655 : Int) * 2616948650047552254188015583232000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2448210033816519099529398683959296 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.hi))) = N3.frac (7616212761655) 1099511627776 := root129_rup_cert (7616212761655 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082F04.g.lo = N3.frac (7616212751603) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7616212751603 : Int) * 1099511627776 = (7616212751603 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.lo))) = q11EdgeS004G025082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082F04.g.hi = N3.frac (7616212761655) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7616212761655 : Int) * 1099511627776 = (7616212761655 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082F04AtanValue.hi))) = q11EdgeS004G025082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082F04.l.lo = N3.frac (258354459679) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (258354459679 : Int) * 137438953472 = (258354459679 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.lo) = q11EdgeS004G025082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082F04.l.hi = N3.frac (4133671357957) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (4133671357957 : Int) * 2199023255552 = (4133671357957 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082F04LogValue.hi) = q11EdgeS004G025082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082F04.a.lo = N3.frac (396486384241) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (396486384241 : Int) * 274877906944 = (396486384241 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS004G025082F04AtanValue.lo = q11EdgeS004G025082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082F04.a.hi = N3.frac (792972768483) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (792972768483 : Int) * 549755813888 = (792972768483 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G025082F04AtanValue.hi = q11EdgeS004G025082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082F04_exact : edge (q11EdgeS004G025082X + frequencyEdge 4) q11EdgeS004G025082Y = q11EdgeS004G025082F04 := by
  rw [q11EdgeS004G025082F04U_exact]
  exact q11EdgeS004G025082F04AtU_exact

end Li2Lean.P0.Q11Data
end
