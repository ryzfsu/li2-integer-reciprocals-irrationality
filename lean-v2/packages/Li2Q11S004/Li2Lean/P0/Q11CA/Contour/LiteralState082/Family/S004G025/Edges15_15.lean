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
def q11EdgeS004G025082E2U : Rat := ((-11232560127618073591 : Rat) / 5950252330075164205000)
def q11EdgeS004G025082E2LogArgument : Rat := ((24916217391142863592556177018627077891635281 : Rat) / 35405502791564920871873344957713282025000000)
def q11EdgeS004G025082E2AtanArgument : Rat := ((-11232560127618073591 : Rat) / 4991602069550000000000)
theorem q11EdgeS004G025082E2U_exact : q11EdgeS004G025082X - 2 = q11EdgeS004G025082E2U := by
  have hBridge1 : q11EdgeS004G025082X = N3.frac (11889272100022710336409) (5950252330075164205000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((11889272100022710336409 : Int) * 1 - (2 : Int) * 5950252330075164205000) * (5950252330075164205000 : Int) = (-11232560127618073591 : Int) * 5950252330075164205000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082X - (2 : Rat)) = N3.frac (-11232560127618073591) (5950252330075164205000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G025082E2U = N3.frac (-11232560127618073591) (5950252330075164205000) := rfl
  have hInt9 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-11232560127618073591 : Int) * 5950252330075164205000 = (-11232560127618073591 : Int) * 5950252330075164205000 := rfl
  have hBridge12 : (q11EdgeS004G025082X - (2 : Rat)) = q11EdgeS004G025082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G025082E2LogArgument_exact : q11EdgeS004G025082E2U ^ 2 + q11EdgeS004G025082Y ^ 2 = q11EdgeS004G025082E2LogArgument := by
  have hBridge1 : q11EdgeS004G025082E2U = N3.frac (-11232560127618073591) (5950252330075164205000) := rfl
  have hInt2 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-11232560127618073591 : Int) * (-11232560127618073591 : Int) * (35405502791564920871873344957713282025000000 : Int) = (126170407020555353677018627077891635281 : Int) * 5950252330075164205000 * 5950252330075164205000 := rfl
  have hBridge6 : (q11EdgeS004G025082E2U * q11EdgeS004G025082E2U) = N3.frac (126170407020555353677018627077891635281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2U ^ 2) = (q11EdgeS004G025082E2U * q11EdgeS004G025082E2U) := pow_two q11EdgeS004G025082E2U
  have hBridge8 : (q11EdgeS004G025082E2U ^ 2) = N3.frac (126170407020555353677018627077891635281) (35405502791564920871873344957713282025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((126170407020555353677018627077891635281 : Int) * 1416220111662596834874933798308531281 + (996643648829433721488100000000000000 : Int) * 35405502791564920871873344957713282025000000) * (35405502791564920871873344957713282025000000 : Int) = (24916217391142863592556177018627077891635281 : Int) * 35405502791564920871873344957713282025000000 * 1416220111662596834874933798308531281 := rfl
  have hBridge21 : ((q11EdgeS004G025082E2U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G025082E2LogArgument = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := rfl
  have hInt23 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (24916217391142863592556177018627077891635281 : Int) * 35405502791564920871873344957713282025000000 = (24916217391142863592556177018627077891635281 : Int) * 35405502791564920871873344957713282025000000 := rfl
  have hBridge26 : ((q11EdgeS004G025082E2U ^ 2) + (q11EdgeS004G025082Y ^ 2)) = q11EdgeS004G025082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G025082E2AtanArgument_exact : q11EdgeS004G025082E2U / q11EdgeS004G025082Y = q11EdgeS004G025082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G025082E2U = N3.frac (-11232560127618073591) (5950252330075164205000) := rfl
  have hBridge2 : q11EdgeS004G025082Y = N3.frac (998320413910000000) (1190050466015032841) := rfl
  have hInt3 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (998320413910000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-11232560127618073591 : Int) * 1190050466015032841 * (4991602069550000000000 : Int) = (-11232560127618073591 : Int) * 5950252330075164205000 * (998320413910000000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G025082E2U / q11EdgeS004G025082Y) = N3.frac (-11232560127618073591) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G025082E2AtanArgument = N3.frac (-11232560127618073591) (4991602069550000000000) := rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-11232560127618073591 : Int) * 4991602069550000000000 = (-11232560127618073591 : Int) * 4991602069550000000000 := rfl
  have hBridge13 : (q11EdgeS004G025082E2U / q11EdgeS004G025082Y) = q11EdgeS004G025082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G025082E2LogK : Int := 0
def q11EdgeS004G025082E2LogDown : Rat := ((386884362341 : Rat) / 549755813888)
def q11EdgeS004G025082E2LogUp : Rat := ((773768724683 : Rat) / 1099511627776)
def q11EdgeS004G025082E2LogY : Rat := ((-162871451547 : Rat) / 936640176229)
theorem q11EdgeS004G025082E2LogK_exact : logRed q11EdgeS004G025082E2LogArgument = q11EdgeS004G025082E2LogK := by
  have hBridge1 : q11EdgeS004G025082E2LogArgument = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := rfl
  have hInt2 : (35405502791564920871873344957713282025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-14962891019602909062435585146323422151148879 : Int) * 24916217391142863592556177018627077891635281 + (10529963312178310621710214793158890645740888 : Int) * 35405502791564920871873344957713282025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G025082E2LogArgument.num = (24916217391142863592556177018627077891635281 : Int) ∧ q11EdgeS004G025082E2LogArgument.den = (35405502791564920871873344957713282025000000 : Nat) := N3.canonical hInt2 (-14962891019602909062435585146323422151148879) (10529963312178310621710214793158890645740888) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 24916217391142863592556177018627077891635281 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (24916217391142863592556177018627077891635281 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 24916217391142863592556177018627077891635281 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 35405502791564920871873344957713282025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (35405502791564920871873344957713282025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 35405502791564920871873344957713282025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24916217391142863592556177018627077891635281 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (24916217391142863592556177018627077891635281 : Int) * 35405502791564920871873344957713282025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G025082E2LogArgument / pow2z (0 : Int)) = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (24916217391142863592556177018627077891635281 : Int) * 3 ≤ (4 : Int) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 66873358992831092709824848774971894425094157 rfl
  have hBridge42 : (q11EdgeS004G025082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt45 : (2 : Int) * 35405502791564920871873344957713282025000000 ≤ (24916217391142863592556177018627077891635281 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3937646590298749033921841140454669624905843 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G025082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 144 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G025082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G025082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 24916217391142863592556177018627077891635281 : Int) - (Nat.log2 35405502791564920871873344957713282025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G025082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G025082E2LogDown_exact : rdn (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK) = q11EdgeS004G025082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G025082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G025082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogArgument = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24916217391142863592556177018627077891635281 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (24916217391142863592556177018627077891635281 : Int) * 35405502791564920871873344957713282025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK) = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35405502791564920871873344957713282025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (773768724682 : Int) * 35405502791564920871873344957713282025000000 ≤ (24916217391142863592556177018627077891635281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1990343579687778314999633845405505771165056 rfl
  have hInt18 : (24916217391142863592556177018627077891635281 : Int) * 1099511627776 < ((773768724682 : Int)+1) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33415159211877142556873711112307776253834943 rfl
  have hBridge19 : (rdn (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK)) = N3.frac (773768724682) 1099511627776 := root129_rdn_cert (773768724682 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082E2LogDown = N3.frac (386884362341) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773768724682 : Int) * 549755813888 = (386884362341 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK)) = q11EdgeS004G025082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082E2LogUp_exact : rup (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK) = q11EdgeS004G025082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G025082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G025082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G025082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogArgument = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := rfl
  have hInt10 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (35405502791564920871873344957713282025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (24916217391142863592556177018627077891635281 : Int) * 1 * (35405502791564920871873344957713282025000000 : Int) = (24916217391142863592556177018627077891635281 : Int) * 35405502791564920871873344957713282025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK) = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (35405502791564920871873344957713282025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((773768724683 : Int)-1) * 35405502791564920871873344957713282025000000 < (24916217391142863592556177018627077891635281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1990343579687778314999633845405505771165055 rfl
  have hInt18 : (24916217391142863592556177018627077891635281 : Int) * 1099511627776 ≤ (773768724683 : Int) * 35405502791564920871873344957713282025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33415159211877142556873711112307776253834944 rfl
  have hBridge19 : (rup (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK)) = N3.frac (773768724683) 1099511627776 := root129_rup_cert (773768724683 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G025082E2LogUp = N3.frac (773768724683) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (773768724683 : Int) * 1099511627776 = (773768724683 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G025082E2LogArgument / pow2z q11EdgeS004G025082E2LogK)) = q11EdgeS004G025082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G025082E2LogY_exact : logCoordinate q11EdgeS004G025082E2LogDown = q11EdgeS004G025082E2LogY := by
  have hBridge1 : q11EdgeS004G025082E2LogDown = N3.frac (386884362341) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((386884362341 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-162871451547 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G025082E2LogDown - (1 : Rat)) = N3.frac (-162871451547) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((386884362341 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (936640176229 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G025082E2LogDown + (1 : Rat)) = N3.frac (936640176229) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-162871451547 : Int) * 549755813888 * (936640176229 : Int) = (-162871451547 : Int) * 549755813888 * (936640176229 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G025082E2LogDown - (1 : Rat)) / (q11EdgeS004G025082E2LogDown + (1 : Rat))) = N3.frac (-162871451547) (936640176229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G025082E2LogDown = ((q11EdgeS004G025082E2LogDown - (1 : Rat)) / (q11EdgeS004G025082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G025082E2LogDown = N3.frac (-162871451547) (936640176229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt23 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-162871451547 : Int) * 936640176229 = (-162871451547 : Int) * 936640176229 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G025082E2LogDown = q11EdgeS004G025082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G025082E2LogH0 : Rat := ((28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556 : Rat) / 28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055)
def q11EdgeS004G025082E2LogH1 : Rat := ((33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567 : Rat) / 97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565)
def q11EdgeS004G025082E2LogH2 : Rat := ((7591554122606702502989767226444071889834204105835662514811836386955709856 : Rat) / 37136364370184139244264304489241130388004116569178469236232734725938036655)
def q11EdgeS004G025082E2LogH3 : Rat := ((8670139730532285441399098279989389774998914780615 : Rat) / 59262757455331236641940917272115981361066902215037)
def q11EdgeS004G025082E2LogH4 : Rat := ((9888987004550454861503732 : Rat) / 86852187152902925489383659)
def q11EdgeS004G025082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082E2LogP1 : Rat := ((26527109729026768693209 : Rat) / 877294819726292176660441)
def q11EdgeS004G025082E2LogP2 : Rat := ((703687550575826645565114876823658117562717681 : Rat) / 769646200718587488856375548988519238455414314481)
def q11EdgeS004G025082E2LogP3 : Rat := ((18666796869075027357944150526758198008338328291877557293418968928329 : Rat) / 675206624912438895350260081622566007054620301257790349749686085926146121)
def q11EdgeS004G025082E2LogP4 : Rat := ((495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761 : Rat) / 592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361)
def q11EdgeS004G025082E2LogP5 : Rat := ((13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049 : Rat) / 519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201)
def q11EdgeS004G025082E2LogP6 : Rat := ((348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241 : Rat) / 455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641)
theorem q11EdgeS004G025082E2LogH6_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 6 0 = q11EdgeS004G025082E2LogH6 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G025082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G025082E2LogH5_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 5 1 = q11EdgeS004G025082E2LogH5 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26527109729026768693209 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 877294819726292176660441 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH6)) = q11EdgeS004G025082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 5 0 q11EdgeS004G025082E2LogH6 q11EdgeS004G025082E2LogH5 q11EdgeS004G025082E2LogH6_exact hBridge32
theorem q11EdgeS004G025082E2LogH4_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 4 2 = q11EdgeS004G025082E2LogH4 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH4 = N3.frac (9888987004550454861503732) (86852187152902925489383659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9650243016989213943264851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26527109729026768693209 : Int) * (1 : Int) * (9650243016989213943264851 : Int) = (26527109729026768693209 : Int) * 877294819726292176660441 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH5) = N3.frac (26527109729026768693209) (9650243016989213943264851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9650243016989213943264851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86852187152902925489383659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9650243016989213943264851 + (26527109729026768693209 : Int) * 9) * (86852187152902925489383659 : Int) = (9888987004550454861503732 : Int) * 9 * 9650243016989213943264851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH5)) = N3.frac (9888987004550454861503732) (86852187152902925489383659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86852187152902925489383659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86852187152902925489383659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9888987004550454861503732 : Int) * 86852187152902925489383659 = (9888987004550454861503732 : Int) * 86852187152902925489383659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH5)) = q11EdgeS004G025082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 4 1 q11EdgeS004G025082E2LogH5 q11EdgeS004G025082E2LogH4 q11EdgeS004G025082E2LogH5_exact hBridge32
theorem q11EdgeS004G025082E2LogH3_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 3 3 = q11EdgeS004G025082E2LogH3 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH3 = N3.frac (8670139730532285441399098279989389774998914780615) (59262757455331236641940917272115981361066902215037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E2LogH4 = N3.frac (9888987004550454861503732) (86852187152902925489383659) := rfl
  have hInt19 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (86852187152902925489383659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8466108207904462377420131038873711623009557459291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26527109729026768693209 : Int) * (9888987004550454861503732 : Int) * (8466108207904462377420131038873711623009557459291 : Int) = (29147360375403294854138177302239735998479617332 : Int) * 877294819726292176660441 * 86852187152902925489383659 := rfl
  have hBridge23 : ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH4) = N3.frac (29147360375403294854138177302239735998479617332) (8466108207904462377420131038873711623009557459291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8466108207904462377420131038873711623009557459291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (59262757455331236641940917272115981361066902215037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8466108207904462377420131038873711623009557459291 + (29147360375403294854138177302239735998479617332 : Int) * 7) * (59262757455331236641940917272115981361066902215037 : Int) = (8670139730532285441399098279989389774998914780615 : Int) * 7 * 8466108207904462377420131038873711623009557459291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH4)) = N3.frac (8670139730532285441399098279989389774998914780615) (59262757455331236641940917272115981361066902215037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (59262757455331236641940917272115981361066902215037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59262757455331236641940917272115981361066902215037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8670139730532285441399098279989389774998914780615 : Int) * 59262757455331236641940917272115981361066902215037 = (8670139730532285441399098279989389774998914780615 : Int) * 59262757455331236641940917272115981361066902215037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH4)) = q11EdgeS004G025082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 3 2 q11EdgeS004G025082E2LogH4 q11EdgeS004G025082E2LogH3 q11EdgeS004G025082E2LogH4_exact hBridge32
theorem q11EdgeS004G025082E2LogH2_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 2 4 = q11EdgeS004G025082E2LogH2 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH2 = N3.frac (7591554122606702502989767226444071889834204105835662514811836386955709856) (37136364370184139244264304489241130388004116569178469236232734725938036655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E2LogH3 = N3.frac (8670139730532285441399098279989389774998914780615) (59262757455331236641940917272115981361066902215037) := rfl
  have hInt19 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (59262757455331236641940917272115981361066902215037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7427272874036827848852860897848226077600823313835693847246546945187607331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26527109729026768693209 : Int) * (8670139730532285441399098279989389774998914780615 : Int) * (7427272874036827848852860897848226077600823313835693847246546945187607331 : Int) = (32856249713974930827381265719169162446676158399993733513057888353620505 : Int) * 877294819726292176660441 * 59262757455331236641940917272115981361066902215037 := rfl
  have hBridge23 : ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH3) = N3.frac (32856249713974930827381265719169162446676158399993733513057888353620505) (7427272874036827848852860897848226077600823313835693847246546945187607331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7427272874036827848852860897848226077600823313835693847246546945187607331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (37136364370184139244264304489241130388004116569178469236232734725938036655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7427272874036827848852860897848226077600823313835693847246546945187607331 + (32856249713974930827381265719169162446676158399993733513057888353620505 : Int) * 5) * (37136364370184139244264304489241130388004116569178469236232734725938036655 : Int) = (7591554122606702502989767226444071889834204105835662514811836386955709856 : Int) * 5 * 7427272874036827848852860897848226077600823313835693847246546945187607331 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH3)) = N3.frac (7591554122606702502989767226444071889834204105835662514811836386955709856) (37136364370184139244264304489241130388004116569178469236232734725938036655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (37136364370184139244264304489241130388004116569178469236232734725938036655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (37136364370184139244264304489241130388004116569178469236232734725938036655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7591554122606702502989767226444071889834204105835662514811836386955709856 : Int) * 37136364370184139244264304489241130388004116569178469236232734725938036655 = (7591554122606702502989767226444071889834204105835662514811836386955709856 : Int) * 37136364370184139244264304489241130388004116569178469236232734725938036655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH3)) = q11EdgeS004G025082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 2 3 q11EdgeS004G025082E2LogH3 q11EdgeS004G025082E2LogH2 q11EdgeS004G025082E2LogH3_exact hBridge32
theorem q11EdgeS004G025082E2LogH1_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 1 5 = q11EdgeS004G025082E2LogH1 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH1 = N3.frac (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567) (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E2LogH2 = N3.frac (7591554122606702502989767226444071889834204105835662514811836386955709856) (37136364370184139244264304489241130388004116569178469236232734725938036655) := rfl
  have hInt19 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (37136364370184139244264304489241130388004116569178469236232734725938036655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (32579540085430594346643935428462185264338141916194461661867976958264152819842674283460954146464855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26527109729026768693209 : Int) * (7591554122606702502989767226444071889834204105835662514811836386955709856 : Int) * (32579540085430594346643935428462185264338141916194461661867976958264152819842674283460954146464855 : Int) = (201381989224233532790956083770719550987347336125300661427409474641199279079803109430606081567904 : Int) * 877294819726292176660441 * 37136364370184139244264304489241130388004116569178469236232734725938036655 := rfl
  have hBridge23 : ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH2) = N3.frac (201381989224233532790956083770719550987347336125300661427409474641199279079803109430606081567904) (32579540085430594346643935428462185264338141916194461661867976958264152819842674283460954146464855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (32579540085430594346643935428462185264338141916194461661867976958264152819842674283460954146464855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 32579540085430594346643935428462185264338141916194461661867976958264152819842674283460954146464855 + (201381989224233532790956083770719550987347336125300661427409474641199279079803109430606081567904 : Int) * 3) * (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 : Int) = (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567 : Int) * 3 * 32579540085430594346643935428462185264338141916194461661867976958264152819842674283460954146464855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH2)) = N3.frac (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567) (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567 : Int) * 97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 = (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567 : Int) * 97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH2)) = q11EdgeS004G025082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 1 4 q11EdgeS004G025082E2LogH2 q11EdgeS004G025082E2LogH1 q11EdgeS004G025082E2LogH2_exact hBridge32
theorem q11EdgeS004G025082E2LogH0_exact : hsum (q11EdgeS004G025082E2LogY ^ 2) 0 6 = q11EdgeS004G025082E2LogH0 := by
  have hBridge1 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt2 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge6 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge8 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G025082E2LogH0 = N3.frac (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556) (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G025082E2LogH1 = N3.frac (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567) (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565) := rfl
  have hInt19 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (26527109729026768693209 : Int) * (33183686053103294945016803679774343917300183924570363646150205382187750657082083611752772391168567 : Int) * (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) = (293422427048082103296470355715665064798086447363210453171298374750252735080638802473165215233274594658527579903675720501 : Int) * 877294819726292176660441 * 97738620256291783039931806285386555793014425748583384985603930874792458459528022850382862439394565 := rfl
  have hBridge23 : ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH1) = N3.frac (293422427048082103296470355715665064798086447363210453171298374750252735080638802473165215233274594658527579903675720501) (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 + (293422427048082103296470355715665064798086447363210453171298374750252735080638802473165215233274594658527579903675720501 : Int) * 1) * (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) = (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556 : Int) * 1 * 28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH1)) = N3.frac (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556) (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556 : Int) * 28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 = (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556 : Int) * 28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G025082E2LogY ^ 2) * q11EdgeS004G025082E2LogH1)) = q11EdgeS004G025082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 0 5 q11EdgeS004G025082E2LogH1 q11EdgeS004G025082E2LogH0 q11EdgeS004G025082E2LogH1_exact hBridge32
theorem q11EdgeS004G025082E2LogP0_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G025082E2LogP0 := by
  have hBridge1 : q11EdgeS004G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G025082E2LogP1_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G025082E2LogP1 := by
  have hBridge1 : q11EdgeS004G025082E2LogP1 = N3.frac (26527109729026768693209) (877294819726292176660441) := rfl
  have hBridge2 : q11EdgeS004G025082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt4 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge8 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge10 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (26527109729026768693209 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 1 * 877294819726292176660441 := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogP0 * (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26527109729026768693209 : Int) * 877294819726292176660441 = (26527109729026768693209 : Int) * 877294819726292176660441 := rfl
  have hBridge19 : (q11EdgeS004G025082E2LogP0 * (q11EdgeS004G025082E2LogY ^ 2)) = q11EdgeS004G025082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 0 q11EdgeS004G025082E2LogP0 q11EdgeS004G025082E2LogP1 q11EdgeS004G025082E2LogP0_exact hBridge19
theorem q11EdgeS004G025082E2LogP2_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G025082E2LogP2 := by
  have hBridge1 : q11EdgeS004G025082E2LogP2 = N3.frac (703687550575826645565114876823658117562717681) (769646200718587488856375548988519238455414314481) := rfl
  have hBridge2 : q11EdgeS004G025082E2LogP1 = N3.frac (26527109729026768693209) (877294819726292176660441) := rfl
  have hBridge3 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt4 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge8 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge10 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge9.trans hBridge8
  have hInt11 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769646200718587488856375548988519238455414314481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26527109729026768693209 : Int) * (26527109729026768693209 : Int) * (769646200718587488856375548988519238455414314481 : Int) = (703687550575826645565114876823658117562717681 : Int) * 877294819726292176660441 * 877294819726292176660441 := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogP1 * (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (703687550575826645565114876823658117562717681) (769646200718587488856375548988519238455414314481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769646200718587488856375548988519238455414314481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769646200718587488856375548988519238455414314481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (703687550575826645565114876823658117562717681 : Int) * 769646200718587488856375548988519238455414314481 = (703687550575826645565114876823658117562717681 : Int) * 769646200718587488856375548988519238455414314481 := rfl
  have hBridge19 : (q11EdgeS004G025082E2LogP1 * (q11EdgeS004G025082E2LogY ^ 2)) = q11EdgeS004G025082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 1 q11EdgeS004G025082E2LogP1 q11EdgeS004G025082E2LogP2 q11EdgeS004G025082E2LogP1_exact hBridge19
theorem q11EdgeS004G025082E2LogP3_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G025082E2LogP3 := by
  have hBridge1 : q11EdgeS004G025082E2LogP3 = N3.frac (18666796869075027357944150526758198008338328291877557293418968928329) (675206624912438895350260081622566007054620301257790349749686085926146121) := rfl
  have hBridge2 : q11EdgeS004G025082E2LogP2 = N3.frac (703687550575826645565114876823658117562717681) (769646200718587488856375548988519238455414314481) := rfl
  have hBridge3 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt4 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge8 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge10 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge9.trans hBridge8
  have hInt11 : (769646200718587488856375548988519238455414314481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (675206624912438895350260081622566007054620301257790349749686085926146121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (703687550575826645565114876823658117562717681 : Int) * (26527109729026768693209 : Int) * (675206624912438895350260081622566007054620301257790349749686085926146121 : Int) = (18666796869075027357944150526758198008338328291877557293418968928329 : Int) * 769646200718587488856375548988519238455414314481 * 877294819726292176660441 := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogP2 * (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (18666796869075027357944150526758198008338328291877557293418968928329) (675206624912438895350260081622566007054620301257790349749686085926146121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (675206624912438895350260081622566007054620301257790349749686085926146121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (675206624912438895350260081622566007054620301257790349749686085926146121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18666796869075027357944150526758198008338328291877557293418968928329 : Int) * 675206624912438895350260081622566007054620301257790349749686085926146121 = (18666796869075027357944150526758198008338328291877557293418968928329 : Int) * 675206624912438895350260081622566007054620301257790349749686085926146121 := rfl
  have hBridge19 : (q11EdgeS004G025082E2LogP2 * (q11EdgeS004G025082E2LogY ^ 2)) = q11EdgeS004G025082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 2 q11EdgeS004G025082E2LogP2 q11EdgeS004G025082E2LogP3 q11EdgeS004G025082E2LogP2_exact hBridge19
theorem q11EdgeS004G025082E2LogP4_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G025082E2LogP4 := by
  have hBridge1 : q11EdgeS004G025082E2LogP4 = N3.frac (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761) (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361) := rfl
  have hBridge2 : q11EdgeS004G025082E2LogP3 = N3.frac (18666796869075027357944150526758198008338328291877557293418968928329) (675206624912438895350260081622566007054620301257790349749686085926146121) := rfl
  have hBridge3 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt4 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge8 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge10 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge9.trans hBridge8
  have hInt11 : (675206624912438895350260081622566007054620301257790349749686085926146121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18666796869075027357944150526758198008338328291877557293418968928329 : Int) * (26527109729026768693209 : Int) * (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 : Int) = (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761 : Int) * 675206624912438895350260081622566007054620301257790349749686085926146121 * 877294819726292176660441 := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogP3 * (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761) (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761 : Int) * 592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 = (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761 : Int) * 592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 := rfl
  have hBridge19 : (q11EdgeS004G025082E2LogP3 * (q11EdgeS004G025082E2LogY ^ 2)) = q11EdgeS004G025082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 3 q11EdgeS004G025082E2LogP3 q11EdgeS004G025082E2LogP4 q11EdgeS004G025082E2LogP3_exact hBridge19
theorem q11EdgeS004G025082E2LogP5_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G025082E2LogP5 := by
  have hBridge1 : q11EdgeS004G025082E2LogP5 = N3.frac (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049) (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201) := rfl
  have hBridge2 : q11EdgeS004G025082E2LogP4 = N3.frac (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761) (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361) := rfl
  have hBridge3 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt4 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge8 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge10 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge9.trans hBridge8
  have hInt11 : (592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (495176168835406583216444432023955958011906997502871985288930433669604772386784542510017761 : Int) * (26527109729026768693209 : Int) * (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 : Int) = (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049 : Int) * 592355274280556260848071553244767004806148034839899302943054126513893687633503168790199166299361 * 877294819726292176660441 := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogP4 * (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049) (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049 : Int) * 519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 = (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049 : Int) * 519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 := rfl
  have hBridge19 : (q11EdgeS004G025082E2LogP4 * (q11EdgeS004G025082E2LogY ^ 2)) = q11EdgeS004G025082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 4 q11EdgeS004G025082E2LogP4 q11EdgeS004G025082E2LogP5 q11EdgeS004G025082E2LogP4_exact hBridge19
theorem q11EdgeS004G025082E2LogP6_exact : (q11EdgeS004G025082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G025082E2LogP6 := by
  have hBridge1 : q11EdgeS004G025082E2LogP6 = N3.frac (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241) (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641) := rfl
  have hBridge2 : q11EdgeS004G025082E2LogP5 = N3.frac (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049) (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201) := rfl
  have hBridge3 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hInt4 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge8 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge10 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge9.trans hBridge8
  have hInt11 : (519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13135592565895915792259554191173461184289819143280162570384726092271762069168947762864610337890330853253350085049 : Int) * (26527109729026768693209 : Int) * (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 : Int) = (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241 : Int) * 519670213563878961593543470685811083459184683542262032776824327860301384844245451792687994490436314574575695689452278201 * 877294819726292176660441 := rfl
  have hBridge15 : (q11EdgeS004G025082E2LogP5 * (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241) (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241 : Int) * 455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 = (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241 : Int) * 455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 := rfl
  have hBridge19 : (q11EdgeS004G025082E2LogP5 * (q11EdgeS004G025082E2LogY ^ 2)) = q11EdgeS004G025082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2LogY ^ 2) 5 q11EdgeS004G025082E2LogP5 q11EdgeS004G025082E2LogP6 q11EdgeS004G025082E2LogP5_exact hBridge19
def q11EdgeS004G025082E2LogPositive : QI := ⟨((-386311609515 : Rat) / 1099511627776), ((-386311608909 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082E2LogPositive_exact : logPos q11EdgeS004G025082E2LogArgument q11EdgeS004G025082E2LogK = q11EdgeS004G025082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G025082E2LogArgument q11EdgeS004G025082E2LogK q11EdgeS004G025082E2LogDown q11EdgeS004G025082E2LogUp q11EdgeS004G025082E2LogY q11EdgeS004G025082E2LogH0 q11EdgeS004G025082E2LogP6 q11EdgeS004G025082E2LogPositive
    q11EdgeS004G025082E2LogDown_exact q11EdgeS004G025082E2LogUp_exact q11EdgeS004G025082E2LogY_exact q11EdgeS004G025082E2LogH0_exact q11EdgeS004G025082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2LogDown = N3.frac (386884362341) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082E2LogUp = N3.frac (773768724683) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082E2LogY = N3.frac (-162871451547) (936640176229) := rfl
  have hBridge7 : q11EdgeS004G025082E2LogH0 = N3.frac (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556) (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055) := rfl
  have hBridge8 : q11EdgeS004G025082E2LogP6 = N3.frac (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241) (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (386884362341 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 386884362340 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G025082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (936640176229 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 936640176228 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-162871451547 : Int) * 1 < (0 : Int) * 936640176229 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 162871451546 rfl
  have hBridge16 : q11EdgeS004G025082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G025082E2LogY) = N3.frac (162871451547) (936640176229) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-162871451547) (936640176229))
  have hInt18 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-162871451547 : Int) * (28875284173061424990941361243435274655053244042187622255896636407066828901514138651071004912207271896260190842823551021556 : Int) * (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) = (-4702959447098629843066880831678392007811141575722327742134407851613861191823899268243351116215165673472796483361909082877840406547132 : Int) * 936640176229 * 28581861746013342887644890887719609590255157594824411802725338032316576166433499848597839696973997301601663262919875301055 := rfl
  have hBridge22 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0) = N3.frac (-4702959447098629843066880831678392007811141575722327742134407851613861191823899268243351116215165673472796483361909082877840406547132) (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-4702959447098629843066880831678392007811141575722327742134407851613861191823899268243351116215165673472796483361909082877840406547132 : Int) * (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) = (-9405918894197259686133761663356784015622283151444655484268815703227722383647798536486702232430331346945592966723818165755680813094264 : Int) * 1 * 26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) = N3.frac (-9405918894197259686133761663356784015622283151444655484268815703227722383647798536486702232430331346945592966723818165755680813094264) (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (427017990095557564591226940320842789780309257316932164419047830825629721095602092209772021422331246055758756867413899862060509769790661749035926359775196789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (162871451547 : Int) * (348449305351309244061728051763949342291420955869502569472742876681084684898888285369662016404298042549504130437844551469699150738732241 : Int) * (427017990095557564591226940320842789780309257316932164419047830825629721095602092209772021422331246055758756867413899862060509769790661749035926359775196789 : Int) = (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * 936640176229 * 455903986325646949104021552216677340480310708289477657662164437435997903342936009552765196818493098660679100822724462946437403038599207443346641 := rfl
  have hBridge32 : ((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) = N3.frac (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827) (427017990095557564591226940320842789780309257316932164419047830825629721095602092209772021422331246055758756867413899862060509769790661749035926359775196789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (936640176229 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-162871451547 : Int) * (-162871451547 : Int) * (877294819726292176660441 : Int) = (26527109729026768693209 : Int) * 936640176229 * 936640176229 := rfl
  have hBridge37 : (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) = N3.frac (26527109729026768693209) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G025082E2LogY ^ 2) = (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogY) := pow_two q11EdgeS004G025082E2LogY
  have hBridge39 : (q11EdgeS004G025082E2LogY ^ 2) = N3.frac (26527109729026768693209) (877294819726292176660441) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 877294819726292176660441 - (26527109729026768693209 : Int) * 1) * (877294819726292176660441 : Int) = (850767709997265407967232 : Int) * 1 * 877294819726292176660441 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2)) = N3.frac (850767709997265407967232) (877294819726292176660441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (427017990095557564591226940320842789780309257316932164419047830825629721095602092209772021422331246055758756867413899862060509769790661749035926359775196789 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (877294819726292176660441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (414106078586644959112516210032291769789693005602166705167306271967451643940323356786063142988630414042617764227794402931062542057715563805256974671678537728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (850767709997265407967232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * 877294819726292176660441 * (414106078586644959112516210032291769789693005602166705167306271967451643940323356786063142988630414042617764227794402931062542057715563805256974671678537728 : Int) = (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * 427017990095557564591226940320842789780309257316932164419047830825629721095602092209772021422331246055758756867413899862060509769790661749035926359775196789 * (850767709997265407967232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))) = N3.frac (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827) (414106078586644959112516210032291769789693005602166705167306271967451643940323356786063142988630414042617764227794402931062542057715563805256974671678537728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (414106078586644959112516210032291769789693005602166705167306271967451643940323356786063142988630414042617764227794402931062542057715563805256974671678537728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * (207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 : Int) = (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * 1 * 414106078586644959112516210032291769789693005602166705167306271967451643940323356786063142988630414042617764227794402931062542057715563805256974671678537728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2)))) = N3.frac (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827) (207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G025082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G025082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G025082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G025082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((773768724683 : Int) * 549755813888 - (386884362341 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G025082E2LogUp - q11EdgeS004G025082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (773768724682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (386884362341 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (773768724682 : Int) = (1 : Int) * 1099511627776 * (386884362341 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G025082E2LogUp - q11EdgeS004G025082E2LogDown) / q11EdgeS004G025082E2LogDown) = N3.frac (1) (773768724682) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-9405918894197259686133761663356784015622283151444655484268815703227722383647798536486702232430331346945592966723818165755680813094264 : Int) * 207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 - (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * 26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595) * (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) = (-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109 : Int) * 26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 * 207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) = N3.frac (-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109) (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G025082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109 : Int) * 1 + (0 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) * (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) = (-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogK : Rat) * L2.lo)) = N3.frac (-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109) (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-9405918894197259686133761663356784015622283151444655484268815703227722383647798536486702232430331346945592966723818165755680813094264 : Int) * 207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 + (56752444153111571357212937859962783184379686167680112998871842776552680427913045964750816088558947799648506329483766759815052868210477446238226827 : Int) * 26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595) * (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) = (-4001126035896722351868066245820869592184957327272331795246961306367305087625471351792898919925595829182925490759704773277187115784176474775382131225017103139 : Int) * 26770920022738851120469114347845171378555669290692504849215928197072593997646174532599925392322416790602752342540787163086859629621595 * 207053039293322479556258105016145884894846502801083352583653135983725821970161678393031571494315207021308882113897201465531271028857781902628487335839268864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) = N3.frac (-4001126035896722351868066245820869592184957327272331795246961306367305087625471351792898919925595829182925490759704773277187115784176474775382131225017103139) (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (773768724682 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4001126035896722351868066245820869592184957327272331795246961306367305087625471351792898919925595829182925490759704773277187115784176474775382131225017103139 : Int) * 773768724682 + (1 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) * (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) = (-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 * 773768724682 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogUp - q11EdgeS004G025082E2LogDown) / q11EdgeS004G025082E2LogDown)) = N3.frac (-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779) (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G025082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779 : Int) * 1 + (0 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) * (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Int) = (-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogUp - q11EdgeS004G025082E2LogDown) / q11EdgeS004G025082E2LogDown)) + ((q11EdgeS004G025082E2LogK : Rat) * L2.hi)) = N3.frac (-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779) (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-386311609515 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 ≤ (-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10940641270434646525269734296330682495217087729394293581810994690664163671987921962761827658085235729901948824450193188562526730426973553171720687419670921216 rfl
  have hInt115 : (-4001126042139491208710339095114292756780863477554097273691773736243207793046266198863333976048185598924409748721040469520401459363832290278534650311222054109 : Int) * 1099511627776 < ((-386311609515 : Int)+1) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 447275890698089850324461479557341173999469924665290810289927788440756536370970348854908774102100656270039691814152892041693176160204451472846116051488866303 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogK : Rat) * L2.lo))) = N3.frac (-386311609515) 1099511627776 := root129_rdn_cert (-386311609515 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-386311608909 : Int)-1) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 < (-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1429734616258901451739132153623263114729246875453696903893665128797713907459522214652313588074002878055006015522137974739466996621386531051717321353064349695 rfl
  have hInt119 : (-4001126035882004882942434893256258033490291166742103080326140080700782998300836339420703563689176659210181202810479800293020706771497475669261501032331391779 : Int) * 1099511627776 ≤ (-386311608909 : Int) * 11387917161132736375594195775888023669216557654059584392100922479104920208358892311616736432187336386171988516264346080604219906587178004644566803471159787520 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9958182544873834923855063622264760554487310778605887488207257350307206300899370096964422844113333508116982500742208105864752909965791473592849482118095437824 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogUp - q11EdgeS004G025082E2LogDown) / q11EdgeS004G025082E2LogDown)) + ((q11EdgeS004G025082E2LogK : Rat) * L2.hi))) = N3.frac (-386311608909) 1099511627776 := root129_rup_cert (-386311608909 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G025082E2LogPositive.lo = N3.frac (-386311609515) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G025082E2LogPositive.hi = N3.frac (-386311608909) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-386311609515 : Int) * 1099511627776 = (-386311609515 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogK : Rat) * L2.lo))) = q11EdgeS004G025082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-386311608909 : Int) * 1099511627776 = (-386311608909 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G025082E2LogY * q11EdgeS004G025082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G025082E2LogY) * q11EdgeS004G025082E2LogP6) / ((1 : Rat) - (q11EdgeS004G025082E2LogY ^ 2))))) + ((q11EdgeS004G025082E2LogUp - q11EdgeS004G025082E2LogDown) / q11EdgeS004G025082E2LogDown)) + ((q11EdgeS004G025082E2LogK : Rat) * L2.hi))) = q11EdgeS004G025082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G025082E2LogValue : QI := ⟨((-386311609515 : Rat) / 1099511627776), ((-386311608909 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G025082E2LogValue_exact : logI q11EdgeS004G025082E2LogArgument = q11EdgeS004G025082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G025082E2LogArgument q11EdgeS004G025082E2LogK q11EdgeS004G025082E2LogPositive q11EdgeS004G025082E2LogValue q11EdgeS004G025082E2LogK_exact q11EdgeS004G025082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2LogArgument = N3.frac (24916217391142863592556177018627077891635281) (35405502791564920871873344957713282025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (35405502791564920871873344957713282025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 35405502791564920871873344957713282024999999 rfl
  have hInt7 : (0 : Int) * 35405502791564920871873344957713282025000000 < (24916217391142863592556177018627077891635281 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24916217391142863592556177018627077891635280 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G025082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082E2LogPositive.lo = N3.frac (-386311609515) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G025082E2LogPositive.hi = N3.frac (-386311608909) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G025082E2LogValue.lo = N3.frac (-386311609515) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G025082E2LogValue.hi = N3.frac (-386311608909) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-386311609515 : Int) * 1099511627776 = (-386311609515 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G025082E2LogPositive.lo = q11EdgeS004G025082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-386311608909 : Int) * 1099511627776 = (-386311608909 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G025082E2LogPositive.hi = q11EdgeS004G025082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G025082E2AtanMagnitude : Rat := ((11232560127618073591 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082E2AtanReduced : Rat := ((11232560127618073591 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082E2AtanRatio : Rat := ((11232560127618073591 : Rat) / 4991602069550000000000)
def q11EdgeS004G025082E2AtanDown : Rat := ((1237110881 : Rat) / 549755813888)
def q11EdgeS004G025082E2AtanUp : Rat := ((2474221763 : Rat) / 1099511627776)
def q11EdgeS004G025082E2AtanIndex : Nat := 0
theorem q11EdgeS004G025082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G025082E2AtanArgument = q11EdgeS004G025082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G025082E2AtanArgument = N3.frac (-11232560127618073591) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-11232560127618073591 : Int) * 1 < (0 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11232560127618073590 rfl
  have hBridge6 : q11EdgeS004G025082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G025082E2AtanArgument) = N3.frac (11232560127618073591) (4991602069550000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-11232560127618073591) (4991602069550000000000))
  have hBridge8 : q11EdgeS004G025082E2AtanMagnitude = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (11232560127618073591 : Int) * 4991602069550000000000 = (11232560127618073591 : Int) * 4991602069550000000000 := rfl
  have hBridge12 : (-q11EdgeS004G025082E2AtanArgument) = q11EdgeS004G025082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G025082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G025082E2AtanMagnitude = q11EdgeS004G025082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G025082E2AtanMagnitude = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (11232560127618073591 : Int) * 1 ≤ (1 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4980369509422381926409 rfl
  have hBridge6 : q11EdgeS004G025082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G025082E2AtanReduced = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hInt8 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (11232560127618073591 : Int) * 4991602069550000000000 = (11232560127618073591 : Int) * 4991602069550000000000 := rfl
  have hBridge11 : q11EdgeS004G025082E2AtanMagnitude = q11EdgeS004G025082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G025082E2AtanIndex_exact : atIdx q11EdgeS004G025082E2AtanReduced = q11EdgeS004G025082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G025082E2AtanReduced = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (11232560127618073591 : Int) * 8 < (1 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4901741588529055411271 rfl
  have hBridge13 : q11EdgeS004G025082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G025082E2AtanIndex]
theorem q11EdgeS004G025082E2AtanRatio_exact : (q11EdgeS004G025082E2AtanReduced - (q11EdgeS004G025082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G025082E2AtanReduced * ((q11EdgeS004G025082E2AtanIndex : Rat) / 4)) = q11EdgeS004G025082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G025082E2AtanReduced = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G025082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G025082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G025082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((11232560127618073591 : Int) * 1 - (0 : Int) * 4991602069550000000000) * (4991602069550000000000 : Int) = (11232560127618073591 : Int) * 4991602069550000000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G025082E2AtanReduced - ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (11232560127618073591) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11232560127618073591 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4991602069550000000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G025082E2AtanReduced * ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G025082E2AtanReduced * ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (11232560127618073591 : Int) * 1 * (4991602069550000000000 : Int) = (11232560127618073591 : Int) * 4991602069550000000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082E2AtanReduced - ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082E2AtanReduced * ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (11232560127618073591) (4991602069550000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G025082E2AtanRatio = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hInt35 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4991602069550000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (11232560127618073591 : Int) * 4991602069550000000000 = (11232560127618073591 : Int) * 4991602069550000000000 := rfl
  have hBridge38 : ((q11EdgeS004G025082E2AtanReduced - ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G025082E2AtanReduced * ((q11EdgeS004G025082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G025082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G025082E2AtanDown_exact : rdn q11EdgeS004G025082E2AtanRatio = q11EdgeS004G025082E2AtanDown := by
  have hBridge1 : q11EdgeS004G025082E2AtanRatio = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hInt2 : 0 < (4991602069550000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (2474221762 : Int) * 4991602069550000000000 ≤ (11232560127618073591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2284294840577767663616 rfl
  have hInt4 : (11232560127618073591 : Int) * 1099511627776 < ((2474221762 : Int)+1) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2707307228972232336383 rfl
  have hBridge5 : (rdn q11EdgeS004G025082E2AtanRatio) = N3.frac (2474221762) 1099511627776 := root129_rdn_cert (2474221762 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2474221762 : Int) * 549755813888 = (1237110881 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G025082E2AtanRatio) = q11EdgeS004G025082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G025082E2AtanUp_exact : rup q11EdgeS004G025082E2AtanRatio = q11EdgeS004G025082E2AtanUp := by
  have hBridge1 : q11EdgeS004G025082E2AtanRatio = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hInt2 : 0 < (4991602069550000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((2474221763 : Int)-1) * 4991602069550000000000 < (11232560127618073591 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2284294840577767663615 rfl
  have hInt4 : (11232560127618073591 : Int) * 1099511627776 ≤ (2474221763 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2707307228972232336384 rfl
  have hBridge5 : (rup q11EdgeS004G025082E2AtanRatio) = N3.frac (2474221763) 1099511627776 := root129_rup_cert (2474221763 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G025082E2AtanUp = N3.frac (2474221763) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2474221763 : Int) * 1099511627776 = (2474221763 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G025082E2AtanRatio) = q11EdgeS004G025082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G025082E2AtanH0 : Rat := ((8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G025082E2AtanH1 : Rat := ((9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G025082E2AtanH2 : Rat := ((19131571674264077000252891460791243397008799201367906282655514112774579717 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G025082E2AtanH3 : Rat := ((9043005764927680973861738091513272321265541334719 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G025082E2AtanH4 : Rat := ((3324532229950243233076535 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G025082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G025082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G025082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G025082E2AtanP1 : Rat := ((1530443331888596161 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G025082E2AtanP2 : Rat := ((2342256792122267698898907719343937921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G025082E2AtanP3 : Rat := ((3584691289074298329932571482110222812974743526222921281 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G025082E2AtanP4 : Rat := ((5486166880242895960391304444223170718902480671607271581205717691501802241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G025082E2AtanP5 : Rat := ((8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G025082E2AtanP6 : Rat := ((12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G025082E2AtanH6_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 6 0 = q11EdgeS004G025082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G025082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G025082E2AtanH5_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 5 1 = q11EdgeS004G025082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1530443331888596161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH6)) = q11EdgeS004G025082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E2AtanDown ^ 2) 5 0 q11EdgeS004G025082E2AtanH6 q11EdgeS004G025082E2AtanH5 q11EdgeS004G025082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_136e8d806a99946c : q11EdgeS004G025082E2AtanH4 = N3.frac (3324532229950243233076535) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanH4_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 4 2 = q11EdgeS004G025082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH4 = N3.frac (3324532229950243233076535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_136e8d806a99946c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1530443331888596161 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1530443331888596161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH5) = N3.frac (-1530443331888596161) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1530443331888596161 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3324532229950243233076535 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH5)) = N3.frac (3324532229950243233076535) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3324532229950243233076535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3324532229950243233076535 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH5)) = q11EdgeS004G025082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E2AtanDown ^ 2) 4 1 q11EdgeS004G025082E2AtanH5 q11EdgeS004G025082E2AtanH4 q11EdgeS004G025082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fb06a2078720f327 : q11EdgeS004G025082E2AtanH3 = N3.frac (9043005764927680973861738091513272321265541334719) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanH3_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 3 3 = q11EdgeS004G025082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH3 = N3.frac (9043005764927680973861738091513272321265541334719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fb06a2078720f327
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E2AtanH4 = N3.frac (3324532229950243233076535) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_136e8d806a99946c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1530443331888596161 : Int) * (3324532229950243233076535 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-5088008182976074794544416961266122220182135 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH4) = N3.frac (-5088008182976074794544416961266122220182135) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-5088008182976074794544416961266122220182135 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9043005764927680973861738091513272321265541334719 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH4)) = N3.frac (9043005764927680973861738091513272321265541334719) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9043005764927680973861738091513272321265541334719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9043005764927680973861738091513272321265541334719 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH4)) = q11EdgeS004G025082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E2AtanDown ^ 2) 3 2 q11EdgeS004G025082E2AtanH4 q11EdgeS004G025082E2AtanH3 q11EdgeS004G025082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f874882392dd3a5 : q11EdgeS004G025082E2AtanH2 = N3.frac (19131571674264077000252891460791243397008799201367906282655514112774579717) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanH2_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 2 4 = q11EdgeS004G025082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH2 = N3.frac (19131571674264077000252891460791243397008799201367906282655514112774579717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f874882392dd3a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E2AtanH3 = N3.frac (9043005764927680973861738091513272321265541334719) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_fb06a2078720f327
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1530443331888596161 : Int) * (9043005764927680973861738091513272321265541334719 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-13839807873163703250357888134231437134973897681049651000607119413759 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH3) = N3.frac (-13839807873163703250357888134231437134973897681049651000607119413759) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-13839807873163703250357888134231437134973897681049651000607119413759 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19131571674264077000252891460791243397008799201367906282655514112774579717 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH3)) = N3.frac (19131571674264077000252891460791243397008799201367906282655514112774579717) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19131571674264077000252891460791243397008799201367906282655514112774579717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19131571674264077000252891460791243397008799201367906282655514112774579717 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH3)) = q11EdgeS004G025082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E2AtanDown ^ 2) 2 3 q11EdgeS004G025082E2AtanH3 q11EdgeS004G025082E2AtanH2 q11EdgeS004G025082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_494ead1513638a85 : q11EdgeS004G025082E2AtanH1 = N3.frac (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanH1_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 1 5 = q11EdgeS004G025082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH1 = N3.frac (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_494ead1513638a85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E2AtanH2 = N3.frac (19131571674264077000252891460791243397008799201367906282655514112774579717) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_6f874882392dd3a5
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1530443331888596161 : Int) * (19131571674264077000252891460791243397008799201367906282655514112774579717 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-29279786297426202121554924372267921821358682991050256101278520015647708160303329921914666437 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH2) = N3.frac (-29279786297426202121554924372267921821358682991050256101278520015647708160303329921914666437) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-29279786297426202121554924372267921821358682991050256101278520015647708160303329921914666437 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH2)) = N3.frac (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH2)) = q11EdgeS004G025082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E2AtanDown ^ 2) 1 4 q11EdgeS004G025082E2AtanH2 q11EdgeS004G025082E2AtanH1 q11EdgeS004G025082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_78f1c9fc824ba793 : q11EdgeS004G025082E2AtanH0 = N3.frac (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanH0_exact : hsum (-q11EdgeS004G025082E2AtanDown ^ 2) 0 6 = q11EdgeS004G025082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge8 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (-1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G025082E2AtanH0 = N3.frac (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78f1c9fc824ba793
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G025082E2AtanH1 = N3.frac (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_494ead1513638a85
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1530443331888596161 : Int) * (9636943479934996109603542783457786686633349435543313439153402850521639755716214053218989063504443 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-14748795888653798089497905179459790103958440041119182737590304949788654298380334860671886507946953652350666256243323 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH1) = N3.frac (-14748795888653798089497905179459790103958440041119182737590304949788654298380334860671886507946953652350666256243323) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-14748795888653798089497905179459790103958440041119182737590304949788654298380334860671886507946953652350666256243323 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH1)) = N3.frac (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G025082E2AtanDown ^ 2)) * q11EdgeS004G025082E2AtanH1)) = q11EdgeS004G025082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G025082E2AtanDown ^ 2) 0 5 q11EdgeS004G025082E2AtanH1 q11EdgeS004G025082E2AtanH0 q11EdgeS004G025082E2AtanH1_exact hBridge33
theorem q11EdgeS004G025082E2AtanP0_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G025082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G025082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e80048c7e0457109 : q11EdgeS004G025082E2AtanP1 = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanP1_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G025082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP1 = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e80048c7e0457109
  have hBridge2 : q11EdgeS004G025082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge10 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1530443331888596161 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2AtanP0 * (q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1530443331888596161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1530443331888596161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E2AtanP0 * (q11EdgeS004G025082E2AtanDown ^ 2)) = q11EdgeS004G025082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2AtanDown ^ 2) 0 q11EdgeS004G025082E2AtanP0 q11EdgeS004G025082E2AtanP1 q11EdgeS004G025082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_cd5f06baaf414814 : q11EdgeS004G025082E2AtanP2 = N3.frac (2342256792122267698898907719343937921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanP2_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G025082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP2 = N3.frac (2342256792122267698898907719343937921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd5f06baaf414814
  have hBridge2 : q11EdgeS004G025082E2AtanP1 = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_e80048c7e0457109
  have hBridge3 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge10 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1530443331888596161 : Int) * (1530443331888596161 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (2342256792122267698898907719343937921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2AtanP1 * (q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (2342256792122267698898907719343937921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2342256792122267698898907719343937921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (2342256792122267698898907719343937921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E2AtanP1 * (q11EdgeS004G025082E2AtanDown ^ 2)) = q11EdgeS004G025082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2AtanDown ^ 2) 1 q11EdgeS004G025082E2AtanP1 q11EdgeS004G025082E2AtanP2 q11EdgeS004G025082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_00b6f14bb505a382 : q11EdgeS004G025082E2AtanP3 = N3.frac (3584691289074298329932571482110222812974743526222921281) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanP3_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G025082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP3 = N3.frac (3584691289074298329932571482110222812974743526222921281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00b6f14bb505a382
  have hBridge2 : q11EdgeS004G025082E2AtanP2 = N3.frac (2342256792122267698898907719343937921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_cd5f06baaf414814
  have hBridge3 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge10 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2342256792122267698898907719343937921 : Int) * (1530443331888596161 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (3584691289074298329932571482110222812974743526222921281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2AtanP2 * (q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (3584691289074298329932571482110222812974743526222921281) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3584691289074298329932571482110222812974743526222921281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (3584691289074298329932571482110222812974743526222921281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E2AtanP2 * (q11EdgeS004G025082E2AtanDown ^ 2)) = q11EdgeS004G025082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2AtanDown ^ 2) 2 q11EdgeS004G025082E2AtanP2 q11EdgeS004G025082E2AtanP3 q11EdgeS004G025082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f661b8048678dc05 : q11EdgeS004G025082E2AtanP4 = N3.frac (5486166880242895960391304444223170718902480671607271581205717691501802241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanP4_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G025082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP4 = N3.frac (5486166880242895960391304444223170718902480671607271581205717691501802241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f661b8048678dc05
  have hBridge2 : q11EdgeS004G025082E2AtanP3 = N3.frac (3584691289074298329932571482110222812974743526222921281) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_00b6f14bb505a382
  have hBridge3 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge10 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3584691289074298329932571482110222812974743526222921281 : Int) * (1530443331888596161 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (5486166880242895960391304444223170718902480671607271581205717691501802241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2AtanP3 * (q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (5486166880242895960391304444223170718902480671607271581205717691501802241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5486166880242895960391304444223170718902480671607271581205717691501802241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (5486166880242895960391304444223170718902480671607271581205717691501802241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E2AtanP3 * (q11EdgeS004G025082E2AtanDown ^ 2)) = q11EdgeS004G025082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2AtanDown ^ 2) 3 q11EdgeS004G025082E2AtanP3 q11EdgeS004G025082E2AtanP4 q11EdgeS004G025082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_418b1742a4bb756e : q11EdgeS004G025082E2AtanP5 = N3.frac (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanP5_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G025082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP5 = N3.frac (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_418b1742a4bb756e
  have hBridge2 : q11EdgeS004G025082E2AtanP4 = N3.frac (5486166880242895960391304444223170718902480671607271581205717691501802241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_f661b8048678dc05
  have hBridge3 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge10 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5486166880242895960391304444223170718902480671607271581205717691501802241 : Int) * (1530443331888596161 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2AtanP4 * (q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E2AtanP4 * (q11EdgeS004G025082E2AtanDown ^ 2)) = q11EdgeS004G025082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2AtanDown ^ 2) 4 q11EdgeS004G025082E2AtanP4 q11EdgeS004G025082E2AtanP5 q11EdgeS004G025082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_5d19fd3b28e60fa1 : q11EdgeS004G025082E2AtanP6 = N3.frac (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanP6_exact : (q11EdgeS004G025082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G025082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G025082E2AtanP6 = N3.frac (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d19fd3b28e60fa1
  have hBridge2 : q11EdgeS004G025082E2AtanP5 = N3.frac (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_418b1742a4bb756e
  have hBridge3 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1237110881 : Int) * (1237110881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1530443331888596161 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G025082E2AtanDown ^ 2) = (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanDown) := pow_two q11EdgeS004G025082E2AtanDown
  have hBridge10 : (q11EdgeS004G025082E2AtanDown ^ 2) = N3.frac (1530443331888596161) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8396267519495802611096896134978134289337725311282104300729038806771449106137588566933796801 : Int) * (1530443331888596161 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G025082E2AtanP5 * (q11EdgeS004G025082E2AtanDown ^ 2)) = N3.frac (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G025082E2AtanP5 * (q11EdgeS004G025082E2AtanDown ^ 2)) = q11EdgeS004G025082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G025082E2AtanDown ^ 2) 5 q11EdgeS004G025082E2AtanP5 q11EdgeS004G025082E2AtanP6 q11EdgeS004G025082E2AtanP5_exact hBridge19
def q11EdgeS004G025082E2AtanSeries : QI := ⟨((42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Rat) / (45045 * 2 ^ 507)), ((42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G025082E2AtanShifted : QI := ⟨((42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Rat) / (45045 * 2 ^ 507)), ((42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G025082E2AtanPositive : QI := ⟨((42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Rat) / (45045 * 2 ^ 507)), ((42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G025082E2AtanValue : QI := ⟨((-2474217587 : Rat) / 1099511627776), ((-2474217585 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_d90b95b142e31547 : q11EdgeS004G025082E2AtanSeries.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_912fa06b87882cb1 : q11EdgeS004G025082E2AtanSeries.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanSeries_exact : atser q11EdgeS004G025082E2AtanRatio = q11EdgeS004G025082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G025082E2AtanRatio q11EdgeS004G025082E2AtanDown q11EdgeS004G025082E2AtanUp q11EdgeS004G025082E2AtanH0 q11EdgeS004G025082E2AtanP6 q11EdgeS004G025082E2AtanSeries
    q11EdgeS004G025082E2AtanDown_exact q11EdgeS004G025082E2AtanUp_exact q11EdgeS004G025082E2AtanH0_exact q11EdgeS004G025082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2AtanDown = N3.frac (1237110881) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G025082E2AtanUp = N3.frac (2474221763) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G025082E2AtanH0 = N3.frac (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_78f1c9fc824ba793
  have hBridge7 : q11EdgeS004G025082E2AtanP6 = N3.frac (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_5d19fd3b28e60fa1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (1237110881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1237110881 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G025082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (1237110881 : Int) * (8737774145316551056316910434702668337624379022178376333901475955020581471392923044852367012796770945551625472464183272837 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (10809595470891580501161693683073111000209300979205009685582405085915827917207175325182514270136351578406574419222207009604844439397 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanH0) = N3.frac (10809595470891580501161693683073111000209300979205009685582405085915827917207175325182514270136351578406574419222207009604844439397) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1237110881 : Int) * (12850011637965154673198594140411439358496654057809561530774983749492975310611314070806419170974447509522680961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) = N3.frac (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) / (13 : Rat)) = N3.frac (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((10809595470891580501161693683073111000209300979205009685582405085915827917207175325182514270136351578406574419222207009604844439397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanH0) - ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) / (13 : Rat))) = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((10809595470891580501161693683073111000209300979205009685582405085915827917207175325182514270136351578406574419222207009604844439397 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (15896889218303325545061979885005833447267870537009011595560748759095937989821611398703025601059488386993859733144636641 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (42470996959138108922447383397784502717124404714079577720021037842783125446758819490662348700450086766098663454318799522213436039467571529488016179635212649 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanH0) + ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) / (13 : Rat))) = N3.frac (42470996959138108922447383397784502717124404714079577720021037842783125446758819490662348700450086766098663454318799522213436039467571529488016179635212649) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2474221763 : Int) * 549755813888 - (1237110881 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G025082E2AtanUp - q11EdgeS004G025082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((42470996959138108922447383397784502717124404714079577720021037842783125446758819490662348700450086766098663454318799522213436039467571529488016179635212649 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanH0) + ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G025082E2AtanUp - q11EdgeS004G025082E2AtanDown)) = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G025082E2AtanSeries.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d90b95b142e31547
  have hBridge52 : q11EdgeS004G025082E2AtanSeries.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_912fa06b87882cb1
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanH0) - ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) / (13 : Rat))) = q11EdgeS004G025082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanH0) + ((q11EdgeS004G025082E2AtanDown * q11EdgeS004G025082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G025082E2AtanUp - q11EdgeS004G025082E2AtanDown)) = q11EdgeS004G025082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a84847630cc262e8 : q11EdgeS004G025082E2AtanShifted.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_721688611a1960fb : q11EdgeS004G025082E2AtanShifted.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanShifted_exact : atanS q11EdgeS004G025082E2AtanReduced = q11EdgeS004G025082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G025082E2AtanReduced q11EdgeS004G025082E2AtanRatio q11EdgeS004G025082E2AtanIndex q11EdgeS004G025082E2AtanSeries q11EdgeS004G025082E2AtanShifted
    q11EdgeS004G025082E2AtanIndex_exact q11EdgeS004G025082E2AtanRatio_exact q11EdgeS004G025082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2AtanSeries.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d90b95b142e31547
  have hBridge5 : q11EdgeS004G025082E2AtanSeries.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_912fa06b87882cb1
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G025082E2AtanSeries.lo) = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G025082E2AtanSeries.hi) = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G025082E2AtanShifted.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a84847630cc262e8
  have hBridge17 : q11EdgeS004G025082E2AtanShifted.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_721688611a1960fb
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G025082E2AtanSeries.lo) = q11EdgeS004G025082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G025082E2AtanSeries.hi) = q11EdgeS004G025082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G025082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3cbec33ef4208030 : q11EdgeS004G025082E2AtanPositive.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8797f25763b52431 : q11EdgeS004G025082E2AtanPositive.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G025082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G025082E2AtanPositive_exact : atanP q11EdgeS004G025082E2AtanMagnitude = q11EdgeS004G025082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G025082E2AtanMagnitude q11EdgeS004G025082E2AtanReduced q11EdgeS004G025082E2AtanShifted q11EdgeS004G025082E2AtanPositive
    q11EdgeS004G025082E2AtanReduced_exact q11EdgeS004G025082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2AtanMagnitude = N3.frac (11232560127618073591) (4991602069550000000000) := rfl
  have hInt5 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (11232560127618073591 : Int) * 1 ≤ (1 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4980369509422381926409 rfl
  have hBridge8 : q11EdgeS004G025082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082E2AtanShifted.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_a84847630cc262e8
  have hBridge10 : q11EdgeS004G025082E2AtanShifted.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_721688611a1960fb
  have hBridge11 : q11EdgeS004G025082E2AtanPositive.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cbec33ef4208030
  have hBridge12 : q11EdgeS004G025082E2AtanPositive.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8797f25763b52431
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G025082E2AtanShifted.lo = q11EdgeS004G025082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G025082E2AtanShifted.hi = q11EdgeS004G025082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G025082E2AtanValue_exact : atanI q11EdgeS004G025082E2AtanArgument = q11EdgeS004G025082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G025082E2AtanArgument q11EdgeS004G025082E2AtanMagnitude q11EdgeS004G025082E2AtanPositive q11EdgeS004G025082E2AtanValue
    q11EdgeS004G025082E2AtanMagnitude_exact q11EdgeS004G025082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2AtanArgument = N3.frac (-11232560127618073591) (4991602069550000000000) := rfl
  have hInt5 : 0 < (4991602069550000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4991602069549999999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-11232560127618073591 : Int) * 1 < (0 : Int) * 4991602069550000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11232560127618073590 rfl
  have hBridge8 : q11EdgeS004G025082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G025082E2AtanPositive.lo = N3.frac (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3cbec33ef4208030
  have hBridge10 : q11EdgeS004G025082E2AtanPositive.hi = N3.frac (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_8797f25763b52431
  have hBridge11 : (-q11EdgeS004G025082E2AtanPositive.hi) = N3.frac (-42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409) (((45045 * 2 ^ 507 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-2474217587 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) ≤ (-42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6016298496925538079295470445428566198524561710873329884455210185895524573511683532255652790935921964425681227559382615412671897292681646145546778423366516736 rfl
  have hInt14 : (-42470996976303534148153422223783531918300329548362488283539546813785411243429335845049109242237097070358306501302979711710965498491674808842696454491394409 : Int) * 1099511627776 < ((-2474217587 : Int)+1) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12857286134457720869151778180952131889360064332519931356155971852618439824446532829308110576593083188708615180315938139609432591809322517705612712810354049023 rfl
  have hBridge15 : (rdn (-q11EdgeS004G025082E2AtanPositive.hi)) = N3.frac (-2474217587) 1099511627776 := root129_rdn_cert (-2474217587 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G025082E2AtanPositive.lo) = N3.frac (-42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519) (((45045 * 2 ^ 507 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-2474217585 : Int)-1) * ((45045 * 2 ^ 507 : Nat) : Int) < (-42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6016298496925538079295591573613335269159984659293129137338486192915157353938140956150508987077698758964354366928492506646417389466965218826804640866543599615 rfl
  have hInt19 : (-42470996959138108922447383397784392551682121872033550440500434752357335880415998018211991464461186231248393990551806510246020697213049662040065487303290519 : Int) * 1099511627776 ≤ (-2474217585 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12857286134457720869151657052767362818724641384100132103272695845598807044020075405413254380451306394169942040946828248375687099635038945024354850367176966144 rfl
  have hBridge20 : (rup (-q11EdgeS004G025082E2AtanPositive.lo)) = N3.frac (-2474217585) 1099511627776 := root129_rup_cert (-2474217585 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G025082E2AtanValue.lo = N3.frac (-2474217587) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G025082E2AtanValue.hi = N3.frac (-2474217585) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-2474217587 : Int) * 1099511627776 = (-2474217587 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G025082E2AtanPositive.hi)) = q11EdgeS004G025082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-2474217585 : Int) * 1099511627776 = (-2474217585 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G025082E2AtanPositive.lo)) = q11EdgeS004G025082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G025082E2 : EV := ⟨⟨((45579055 : Rat) / 137438953472), ((364632443 : Rat) / 1099511627776)⟩, ⟨((-386311609515 : Rat) / 2199023255552), ((-386311608909 : Rat) / 2199023255552)⟩, ⟨((-2474217587 : Rat) / 1099511627776), ((-2474217585 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G025082E2AtU_exact : edge q11EdgeS004G025082E2U q11EdgeS004G025082Y = q11EdgeS004G025082E2 := by
  refine q11Edge082_exact q11EdgeS004G025082E2U q11EdgeS004G025082Y q11EdgeS004G025082E2LogArgument q11EdgeS004G025082E2AtanArgument q11EdgeS004G025082E2LogValue q11EdgeS004G025082E2AtanValue q11EdgeS004G025082E2
    q11EdgeS004G025082E2LogArgument_exact q11EdgeS004G025082E2AtanArgument_exact q11EdgeS004G025082E2LogValue_exact q11EdgeS004G025082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G025082E2U = N3.frac (-11232560127618073591) (5950252330075164205000) := rfl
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
  have hInt16 : 0 < (5950252330075164205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5950252330075164204999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-11232560127618073591 : Int) * 1 < (0 : Int) * 5950252330075164205000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11232560127618073590 rfl
  have hBridge19 : q11EdgeS004G025082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1190050466015032841 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190050466015032840 rfl
  have hInt22 : (0 : Int) * 1190050466015032841 ≤ (998320413910000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 998320413910000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G025082E2LogValue.lo = N3.frac (-386311609515) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G025082E2LogValue.hi = N3.frac (-386311608909) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-386311609515 : Int) * (2199023255552 : Int) = (-386311609515 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) = N3.frac (-386311609515) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-386311608909 : Int) * (2199023255552 : Int) = (-386311608909 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) = N3.frac (-386311608909) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G025082E2AtanValue.lo = N3.frac (-2474217587) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G025082E2AtanValue.hi = N3.frac (-2474217585) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-386311608909 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2585334864461 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2585334864461) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-11232560127618073591 : Int) * (-2585334864461 : Int) * (13084743250237761270940077916160000 : Int) = (29039929315085505150161908549451 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) - (1 : Rat))) = N3.frac (29039929315085505150161908549451) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (998320413910000000 : Int) * (-2474217587 : Int) * (10222455664248250992921935872 : Int) = (-19297358793415948712265625 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.lo) = N3.frac (-19297358793415948712265625) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((29039929315085505150161908549451 : Int) * 10222455664248250992921935872 + (-19297358793415948712265625 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (4339310059513090798461908549451 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge57 : ((q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.lo)) = N3.frac (4339310059513090798461908549451) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-386311609515 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2585334865067 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) - (1 : Rat)) = N3.frac (-2585334865067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5950252330075164205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-11232560127618073591 : Int) * (-2585334865067 : Int) * (13084743250237761270940077916160000 : Int) = (29039929321892436587498461145597 : Int) * 5950252330075164205000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) - (1 : Rat))) = N3.frac (29039929321892436587498461145597) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1190050466015032841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (998320413910000000 : Int) * (-2474217585 : Int) * (10222455664248250992921935872 : Int) = (-19297358777817192244921875 : Int) * 1190050466015032841 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.hi) = N3.frac (-19297358777817192244921875) (10222455664248250992921935872) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (10222455664248250992921935872 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (13084743250237761270940077916160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((29039929321892436587498461145597 : Int) * 10222455664248250992921935872 + (-19297358777817192244921875 : Int) * 13084743250237761270940077916160000) * (13084743250237761270940077916160000 : Int) = (4339310086286430513998461145597 : Int) * 13084743250237761270940077916160000 * 10222455664248250992921935872 := rfl
  have hBridge77 : ((q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.hi)) = N3.frac (4339310086286430513998461145597) (13084743250237761270940077916160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (364632440 : Int) * 13084743250237761270940077916160000 ≤ (4339310059513090798461908549451 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8852284425437358921978983770750976 rfl
  have hInt80 : (4339310059513090798461908549451 : Int) * 1099511627776 < ((364632440 : Int)+1) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4232458824800402348961094145409023 rfl
  have hBridge81 : (rdn ((q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.lo))) = N3.frac (364632440) 1099511627776 := root129_rdn_cert (364632440 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (13084743250237761270940077916160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((364632443 : Int)-1) * 13084743250237761270940077916160000 < (4339310086286430513998461145597 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12120396256591260122314755142582271 rfl
  have hInt84 : (4339310086286430513998461145597 : Int) * 1099511627776 ≤ (364632443 : Int) * 13084743250237761270940077916160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 964346993646501148625322773577728 rfl
  have hBridge85 : (rup ((q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.hi))) = N3.frac (364632443) 1099511627776 := root129_rup_cert (364632443 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G025082E2.g.lo = N3.frac (45579055) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (364632440 : Int) * 137438953472 = (45579055 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.lo))) = q11EdgeS004G025082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G025082E2.g.hi = N3.frac (364632443) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (364632443 : Int) * 1099511627776 = (364632443 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G025082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G025082Y * q11EdgeS004G025082E2AtanValue.hi))) = q11EdgeS004G025082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G025082E2.l.lo = N3.frac (-386311609515) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-386311609515 : Int) * 2199023255552 = (-386311609515 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.lo) = q11EdgeS004G025082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G025082E2.l.hi = N3.frac (-386311608909) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-386311608909 : Int) * 2199023255552 = (-386311608909 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G025082E2LogValue.hi) = q11EdgeS004G025082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G025082E2.a.lo = N3.frac (-2474217587) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-2474217587 : Int) * 1099511627776 = (-2474217587 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G025082E2AtanValue.lo = q11EdgeS004G025082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G025082E2.a.hi = N3.frac (-2474217585) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-2474217585 : Int) * 1099511627776 = (-2474217585 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G025082E2AtanValue.hi = q11EdgeS004G025082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G025082E2_exact : edge (q11EdgeS004G025082X - 2) q11EdgeS004G025082Y = q11EdgeS004G025082E2 := by
  rw [q11EdgeS004G025082E2U_exact]
  exact q11EdgeS004G025082E2AtU_exact

end Li2Lean.P0.Q11Data
end
