/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G032.Coordinates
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
def q11EdgeS001G032082E0U : Rat := ((12029673025045292181529 : Rat) / 5015492509685138605000)
def q11EdgeS001G032082E0LogArgument : Rat := ((145119254439701527686170180492157655888777841 : Rat) / 25155165114707730163477834798061346025000000)
def q11EdgeS001G032082E0AtanArgument : Rat := ((12029673025045292181529 : Rat) / 637354964050000000000)
theorem q11EdgeS001G032082E0U_exact : q11EdgeS001G032082X = q11EdgeS001G032082E0U := by
  have hBridge1 : q11EdgeS001G032082X = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082E0U = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029673025045292181529 : Int) * 5015492509685138605000 = (12029673025045292181529 : Int) * 5015492509685138605000 := rfl
  have hBridge6 : q11EdgeS001G032082X = q11EdgeS001G032082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS001G032082E0LogArgument_exact : q11EdgeS001G032082E0U ^ 2 + q11EdgeS001G032082Y ^ 2 = q11EdgeS001G032082E0LogArgument := by
  have hBridge1 : q11EdgeS001G032082E0U = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hInt2 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12029673025045292181529 : Int) * (12029673025045292181529 : Int) * (25155165114707730163477834798061346025000000 : Int) = (144713033089502350893767680492157655888777841 : Int) * 5015492509685138605000 * 5015492509685138605000 := rfl
  have hBridge6 : (q11EdgeS001G032082E0U * q11EdgeS001G032082E0U) = N3.frac (144713033089502350893767680492157655888777841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0U ^ 2) = (q11EdgeS001G032082E0U * q11EdgeS001G032082E0U) := pow_two q11EdgeS001G032082E0U
  have hBridge8 : (q11EdgeS001G032082E0U ^ 2) = N3.frac (144713033089502350893767680492157655888777841) (25155165114707730163477834798061346025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt10 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127470992810000000 : Int) * (127470992810000000 : Int) * (1006206604588309206539113391922453841 : Int) = (16248854007967071696100000000000000 : Int) * 1003098501937027721 * 1003098501937027721 := rfl
  have hBridge14 : (q11EdgeS001G032082Y * q11EdgeS001G032082Y) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G032082Y ^ 2) = (q11EdgeS001G032082Y * q11EdgeS001G032082Y) := pow_two q11EdgeS001G032082Y
  have hBridge16 : (q11EdgeS001G032082Y ^ 2) = N3.frac (16248854007967071696100000000000000) (1006206604588309206539113391922453841) := hBridge15.trans hBridge14
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1006206604588309206539113391922453841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144713033089502350893767680492157655888777841 : Int) * 1006206604588309206539113391922453841 + (16248854007967071696100000000000000 : Int) * 25155165114707730163477834798061346025000000) * (25155165114707730163477834798061346025000000 : Int) = (145119254439701527686170180492157655888777841 : Int) * 25155165114707730163477834798061346025000000 * 1006206604588309206539113391922453841 := rfl
  have hBridge21 : ((q11EdgeS001G032082E0U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = N3.frac (145119254439701527686170180492157655888777841) (25155165114707730163477834798061346025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G032082E0LogArgument = N3.frac (145119254439701527686170180492157655888777841) (25155165114707730163477834798061346025000000) := rfl
  have hInt23 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (145119254439701527686170180492157655888777841 : Int) * 25155165114707730163477834798061346025000000 = (145119254439701527686170180492157655888777841 : Int) * 25155165114707730163477834798061346025000000 := rfl
  have hBridge26 : ((q11EdgeS001G032082E0U ^ 2) + (q11EdgeS001G032082Y ^ 2)) = q11EdgeS001G032082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G032082E0AtanArgument_exact : q11EdgeS001G032082E0U / q11EdgeS001G032082Y = q11EdgeS001G032082E0AtanArgument := by
  have hBridge1 : q11EdgeS001G032082E0U = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge2 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
  have hInt3 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (127470992810000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12029673025045292181529 : Int) * 1003098501937027721 * (637354964050000000000 : Int) = (12029673025045292181529 : Int) * 5015492509685138605000 * (127470992810000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G032082E0U / q11EdgeS001G032082Y) = N3.frac (12029673025045292181529) (637354964050000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G032082E0AtanArgument = N3.frac (12029673025045292181529) (637354964050000000000) := rfl
  have hInt10 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12029673025045292181529 : Int) * 637354964050000000000 = (12029673025045292181529 : Int) * 637354964050000000000 := rfl
  have hBridge13 : (q11EdgeS001G032082E0U / q11EdgeS001G032082Y) = q11EdgeS001G032082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G032082E0LogK : Int := 3
def q11EdgeS001G032082E0LogDown : Rat := ((792880442957 : Rat) / 1099511627776)
def q11EdgeS001G032082E0LogUp : Rat := ((396440221479 : Rat) / 549755813888)
def q11EdgeS001G032082E0LogY : Rat := ((-306631184819 : Rat) / 1892392070733)
theorem q11EdgeS001G032082E0LogK_exact : logRed q11EdgeS001G032082E0LogArgument = q11EdgeS001G032082E0LogK := by
  have hBridge1 : q11EdgeS001G032082E0LogArgument = N3.frac (145119254439701527686170180492157655888777841) (25155165114707730163477834798061346025000000) := rfl
  have hInt2 : (25155165114707730163477834798061346025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (2324218577807312875195334459558913896943761 : Int) * 145119254439701527686170180492157655888777841 + (-13408334456492773899688591366699292419186056 : Int) * 25155165114707730163477834798061346025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G032082E0LogArgument.num = (145119254439701527686170180492157655888777841 : Int) ∧ q11EdgeS001G032082E0LogArgument.den = (25155165114707730163477834798061346025000000 : Nat) := N3.canonical hInt2 (2324218577807312875195334459558913896943761) (-13408334456492773899688591366699292419186056) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 145119254439701527686170180492157655888777841 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (145119254439701527686170180492157655888777841 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 145119254439701527686170180492157655888777841 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25155165114707730163477834798061346025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25155165114707730163477834798061346025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25155165114707730163477834798061346025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (100620660458830920653911339192245384100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (145119254439701527686170180492157655888777841 : Int) * 1 * (100620660458830920653911339192245384100000000 : Int) = (145119254439701527686170180492157655888777841 : Int) * 25155165114707730163477834798061346025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G032082E0LogArgument / pow2z (2 : Int)) = N3.frac (145119254439701527686170180492157655888777841) (100620660458830920653911339192245384100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (100620660458830920653911339192245384100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 100620660458830920653911339192245384099999999 rfl
  have hInt41 : (4 : Int) * 100620660458830920653911339192245384100000000 < (145119254439701527686170180492157655888777841 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32875121483780900442865184707491431266333522 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G032082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G032082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G032082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 145119254439701527686170180492157655888777841 : Int) - (Nat.log2 25155165114707730163477834798061346025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G032082E0LogArgument (2) he hBridge42
theorem q11EdgeS001G032082E0LogDown_exact : rdn (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK) = q11EdgeS001G032082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogArgument = N3.frac (145119254439701527686170180492157655888777841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201241320917661841307822678384490768200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145119254439701527686170180492157655888777841 : Int) * 1 * (201241320917661841307822678384490768200000000 : Int) = (145119254439701527686170180492157655888777841 : Int) * 25155165114707730163477834798061346025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK) = N3.frac (145119254439701527686170180492157655888777841) (201241320917661841307822678384490768200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201241320917661841307822678384490768200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (792880442957 : Int) * 201241320917661841307822678384490768200000000 ≤ (145119254439701527686170180492157655888777841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188231084932220609578795579397386401748911616 rfl
  have hInt18 : (145119254439701527686170180492157655888777841 : Int) * 1099511627776 < ((792880442957 : Int)+1) * 201241320917661841307822678384490768200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13010235985441231729027098987104366451088383 rfl
  have hBridge19 : (rdn (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK)) = N3.frac (792880442957) 1099511627776 := root129_rdn_cert (792880442957 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082E0LogDown = N3.frac (792880442957) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792880442957 : Int) * 1099511627776 = (792880442957 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK)) = q11EdgeS001G032082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082E0LogUp_exact : rup (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK) = q11EdgeS001G032082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G032082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS001G032082E0LogK]
  have hBridge8 : pow2z q11EdgeS001G032082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogArgument = N3.frac (145119254439701527686170180492157655888777841) (25155165114707730163477834798061346025000000) := rfl
  have hInt10 : (25155165114707730163477834798061346025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (201241320917661841307822678384490768200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145119254439701527686170180492157655888777841 : Int) * 1 * (201241320917661841307822678384490768200000000 : Int) = (145119254439701527686170180492157655888777841 : Int) * 25155165114707730163477834798061346025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK) = N3.frac (145119254439701527686170180492157655888777841) (201241320917661841307822678384490768200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (201241320917661841307822678384490768200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((792880442958 : Int)-1) * 201241320917661841307822678384490768200000000 < (145119254439701527686170180492157655888777841 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 188231084932220609578795579397386401748911615 rfl
  have hInt18 : (145119254439701527686170180492157655888777841 : Int) * 1099511627776 ≤ (792880442958 : Int) * 201241320917661841307822678384490768200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13010235985441231729027098987104366451088384 rfl
  have hBridge19 : (rup (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK)) = N3.frac (792880442958) 1099511627776 := root129_rup_cert (792880442958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G032082E0LogUp = N3.frac (396440221479) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (792880442958 : Int) * 549755813888 = (396440221479 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G032082E0LogArgument / pow2z q11EdgeS001G032082E0LogK)) = q11EdgeS001G032082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G032082E0LogY_exact : logCoordinate q11EdgeS001G032082E0LogDown = q11EdgeS001G032082E0LogY := by
  have hBridge1 : q11EdgeS001G032082E0LogDown = N3.frac (792880442957) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((792880442957 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-306631184819 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G032082E0LogDown - (1 : Rat)) = N3.frac (-306631184819) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((792880442957 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1892392070733 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G032082E0LogDown + (1 : Rat)) = N3.frac (1892392070733) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-306631184819 : Int) * 1099511627776 * (1892392070733 : Int) = (-306631184819 : Int) * 1099511627776 * (1892392070733 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G032082E0LogDown - (1 : Rat)) / (q11EdgeS001G032082E0LogDown + (1 : Rat))) = N3.frac (-306631184819) (1892392070733) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G032082E0LogDown = ((q11EdgeS001G032082E0LogDown - (1 : Rat)) / (q11EdgeS001G032082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G032082E0LogDown = N3.frac (-306631184819) (1892392070733) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt23 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-306631184819 : Int) * 1892392070733 = (-306631184819 : Int) * 1892392070733 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G032082E0LogDown = q11EdgeS001G032082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G032082E0LogH0 : Rat := ((228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108 : Rat) / 226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865)
def q11EdgeS001G032082E0LogH1 : Rat := ((21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363 : Rat) / 63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785)
def q11EdgeS001G032082E0LogH2 : Rat := ((3604070571186316905655664346521209990780269376569139359912740571889106753888 : Rat) / 17681839635005235749953048120387617372183632497146536154019249906887153499065)
def q11EdgeS001G032082E0LogH3 : Rat := ((144013426680694197548913917691862233245269737765415 : Rat) / 987495678618698966507519705406476711363382516873117)
def q11EdgeS001G032082E0LogH4 : Rat := ((4470981043848442450143892 : Rat) / 39392625243104448426730179)
def q11EdgeS001G032082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082E0LogP1 : Rat := ((94022683503503736062761 : Rat) / 3581147749373131675157289)
def q11EdgeS001G032082E0LogP2 : Rat := ((8840265013200033583805303444684491954130943121 : Rat) / 12824619202840246318279476693590606641082889829521)
def q11EdgeS001G032082E0LogP3 : Rat := ((831185439423204035170610076763264710784819895215527537160212177217081 : Rat) / 45926856194818794155722202910097707460217227265315678322127921836070528569)
def q11EdgeS001G032082E0LogP4 : Rat := ((78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641 : Rat) / 164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441)
def q11EdgeS001G032082E0LogP5 : Rat := ((7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801 : Rat) / 588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449)
def q11EdgeS001G032082E0LogP6 : Rat := ((690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561 : Rat) / 2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761)
theorem q11EdgeS001G032082E0LogH6_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 6 0 = q11EdgeS001G032082E0LogH6 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G032082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G032082E0LogH5_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 5 1 = q11EdgeS001G032082E0LogH5 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94022683503503736062761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3581147749373131675157289 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH6)) = q11EdgeS001G032082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 5 0 q11EdgeS001G032082E0LogH6 q11EdgeS001G032082E0LogH5 q11EdgeS001G032082E0LogH6_exact hBridge32
theorem q11EdgeS001G032082E0LogH4_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 4 2 = q11EdgeS001G032082E0LogH4 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH4 = N3.frac (4470981043848442450143892) (39392625243104448426730179) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (39392625243104448426730179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94022683503503736062761 : Int) * (1 : Int) * (39392625243104448426730179 : Int) = (94022683503503736062761 : Int) * 3581147749373131675157289 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH5) = N3.frac (94022683503503736062761) (39392625243104448426730179) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (39392625243104448426730179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (39392625243104448426730179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 39392625243104448426730179 + (94022683503503736062761 : Int) * 9) * (39392625243104448426730179 : Int) = (4470981043848442450143892 : Int) * 9 * 39392625243104448426730179 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH5)) = N3.frac (4470981043848442450143892) (39392625243104448426730179) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39392625243104448426730179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39392625243104448426730179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4470981043848442450143892 : Int) * 39392625243104448426730179 = (4470981043848442450143892 : Int) * 39392625243104448426730179 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH5)) = q11EdgeS001G032082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 4 1 q11EdgeS001G032082E0LogH5 q11EdgeS001G032082E0LogH4 q11EdgeS001G032082E0LogH5_exact hBridge32
theorem q11EdgeS001G032082E0LogH3_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 3 3 = q11EdgeS001G032082E0LogH3 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH3 = N3.frac (144013426680694197548913917691862233245269737765415) (987495678618698966507519705406476711363382516873117) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E0LogH4 = N3.frac (4470981043848442450143892) (39392625243104448426730179) := rfl
  have hInt19 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (39392625243104448426730179 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (141070811231242709501074243629496673051911788124731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94022683503503736062761 : Int) * (4470981043848442450143892 : Int) * (141070811231242709501074243629496673051911788124731 : Int) = (420373635635926863977096294623651456193992805812 : Int) * 3581147749373131675157289 * 39392625243104448426730179 := rfl
  have hBridge23 : ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH4) = N3.frac (420373635635926863977096294623651456193992805812) (141070811231242709501074243629496673051911788124731) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (141070811231242709501074243629496673051911788124731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (987495678618698966507519705406476711363382516873117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 141070811231242709501074243629496673051911788124731 + (420373635635926863977096294623651456193992805812 : Int) * 7) * (987495678618698966507519705406476711363382516873117 : Int) = (144013426680694197548913917691862233245269737765415 : Int) * 7 * 141070811231242709501074243629496673051911788124731 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH4)) = N3.frac (144013426680694197548913917691862233245269737765415) (987495678618698966507519705406476711363382516873117) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (987495678618698966507519705406476711363382516873117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (987495678618698966507519705406476711363382516873117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (144013426680694197548913917691862233245269737765415 : Int) * 987495678618698966507519705406476711363382516873117 = (144013426680694197548913917691862233245269737765415 : Int) * 987495678618698966507519705406476711363382516873117 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH4)) = q11EdgeS001G032082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 3 2 q11EdgeS001G032082E0LogH4 q11EdgeS001G032082E0LogH3 q11EdgeS001G032082E0LogH4_exact hBridge32
theorem q11EdgeS001G032082E0LogH2_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 2 4 = q11EdgeS001G032082E0LogH2 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH2 = N3.frac (3604070571186316905655664346521209990780269376569139359912740571889106753888) (17681839635005235749953048120387617372183632497146536154019249906887153499065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E0LogH3 = N3.frac (144013426680694197548913917691862233245269737765415) (987495678618698966507519705406476711363382516873117) := rfl
  have hInt19 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (987495678618698966507519705406476711363382516873117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3536367927001047149990609624077523474436726499429307230803849981377430699813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94022683503503736062761 : Int) * (144013426680694197548913917691862233245269737765415 : Int) * (3536367927001047149990609624077523474436726499429307230803849981377430699813 : Int) = (13540528837053951133010944488737303268708575427966425821778118102335210815 : Int) * 3581147749373131675157289 * 987495678618698966507519705406476711363382516873117 := rfl
  have hBridge23 : ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH3) = N3.frac (13540528837053951133010944488737303268708575427966425821778118102335210815) (3536367927001047149990609624077523474436726499429307230803849981377430699813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3536367927001047149990609624077523474436726499429307230803849981377430699813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17681839635005235749953048120387617372183632497146536154019249906887153499065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3536367927001047149990609624077523474436726499429307230803849981377430699813 + (13540528837053951133010944488737303268708575427966425821778118102335210815 : Int) * 5) * (17681839635005235749953048120387617372183632497146536154019249906887153499065 : Int) = (3604070571186316905655664346521209990780269376569139359912740571889106753888 : Int) * 5 * 3536367927001047149990609624077523474436726499429307230803849981377430699813 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH3)) = N3.frac (3604070571186316905655664346521209990780269376569139359912740571889106753888) (17681839635005235749953048120387617372183632497146536154019249906887153499065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17681839635005235749953048120387617372183632497146536154019249906887153499065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17681839635005235749953048120387617372183632497146536154019249906887153499065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3604070571186316905655664346521209990780269376569139359912740571889106753888 : Int) * 17681839635005235749953048120387617372183632497146536154019249906887153499065 = (3604070571186316905655664346521209990780269376569139359912740571889106753888 : Int) * 17681839635005235749953048120387617372183632497146536154019249906887153499065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH3)) = q11EdgeS001G032082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 2 3 q11EdgeS001G032082E0LogH3 q11EdgeS001G032082E0LogH2 q11EdgeS001G032082E0LogH3_exact hBridge32
theorem q11EdgeS001G032082E0LogH1_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 1 5 = q11EdgeS001G032082E0LogH1 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH1 = N3.frac (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363) (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E0LogH2 = N3.frac (3604070571186316905655664346521209990780269376569139359912740571889106753888) (17681839635005235749953048120387617372183632497146536154019249906887153499065) := rfl
  have hInt19 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (17681839635005235749953048120387617372183632497146536154019249906887153499065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94022683503503736062761 : Int) * (3604070571186316905655664346521209990780269376569139359912740571889106753888 : Int) * (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) = (338864386638943005984163023203176843090849173898176664040211530815537462786395780821772754548764768 : Int) * 3581147749373131675157289 * 17681839635005235749953048120387617372183632497146536154019249906887153499065 := rfl
  have hBridge23 : ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH2) = N3.frac (338864386638943005984163023203176843090849173898176664040211530815537462786395780821772754548764768) (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 + (338864386638943005984163023203176843090849173898176664040211530815537462786395780821772754548764768 : Int) * 3) * (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) = (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363 : Int) * 3 * 63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH2)) = N3.frac (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363) (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363 : Int) * 63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 = (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363 : Int) * 63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH2)) = q11EdgeS001G032082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 1 4 q11EdgeS001G032082E0LogH2 q11EdgeS001G032082E0LogH1 q11EdgeS001G032082E0LogH2_exact hBridge32
theorem q11EdgeS001G032082E0LogH0_exact : hsum (q11EdgeS001G032082E0LogY ^ 2) 0 6 = q11EdgeS001G032082E0LogH0 := by
  have hBridge1 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt2 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge6 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge8 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G032082E0LogH0 = N3.frac (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108) (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G032082E0LogH1 = N3.frac (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363) (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785) := rfl
  have hInt19 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (94022683503503736062761 : Int) * (21445957791197488356661075108374842677177152186214574004443966608868314654561072372280975378078576363 : Int) * (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) = (2016406501831261509466748261682615847806842626094861422461796620973241206827405160733265810548648542212943925035381699118243 : Int) * 3581147749373131675157289 * 63321280213675636052030736255514997502258909036949192021211265234158331575324029774377607870589434785 := rfl
  have hBridge23 : ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH1) = N3.frac (2016406501831261509466748261682615847806842626094861422461796620973241206827405160733265810548648542212943925035381699118243) (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 + (2016406501831261509466748261682615847806842626094861422461796620973241206827405160733265810548648542212943925035381699118243 : Int) * 1) * (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) = (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108 : Int) * 1 * 226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH1)) = N3.frac (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108) (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108 : Int) * 226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 = (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108 : Int) * 226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G032082E0LogY ^ 2) * q11EdgeS001G032082E0LogH1)) = q11EdgeS001G032082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 0 5 q11EdgeS001G032082E0LogH1 q11EdgeS001G032082E0LogH0 q11EdgeS001G032082E0LogH1_exact hBridge32
theorem q11EdgeS001G032082E0LogP0_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G032082E0LogP0 := by
  have hBridge1 : q11EdgeS001G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G032082E0LogP1_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G032082E0LogP1 := by
  have hBridge1 : q11EdgeS001G032082E0LogP1 = N3.frac (94022683503503736062761) (3581147749373131675157289) := rfl
  have hBridge2 : q11EdgeS001G032082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt4 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge8 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge10 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (94022683503503736062761 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1 * 3581147749373131675157289 := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogP0 * (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (94022683503503736062761 : Int) * 3581147749373131675157289 = (94022683503503736062761 : Int) * 3581147749373131675157289 := rfl
  have hBridge19 : (q11EdgeS001G032082E0LogP0 * (q11EdgeS001G032082E0LogY ^ 2)) = q11EdgeS001G032082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 0 q11EdgeS001G032082E0LogP0 q11EdgeS001G032082E0LogP1 q11EdgeS001G032082E0LogP0_exact hBridge19
theorem q11EdgeS001G032082E0LogP2_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G032082E0LogP2 := by
  have hBridge1 : q11EdgeS001G032082E0LogP2 = N3.frac (8840265013200033583805303444684491954130943121) (12824619202840246318279476693590606641082889829521) := rfl
  have hBridge2 : q11EdgeS001G032082E0LogP1 = N3.frac (94022683503503736062761) (3581147749373131675157289) := rfl
  have hBridge3 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt4 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge8 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge10 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge9.trans hBridge8
  have hInt11 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12824619202840246318279476693590606641082889829521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (94022683503503736062761 : Int) * (94022683503503736062761 : Int) * (12824619202840246318279476693590606641082889829521 : Int) = (8840265013200033583805303444684491954130943121 : Int) * 3581147749373131675157289 * 3581147749373131675157289 := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogP1 * (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (8840265013200033583805303444684491954130943121) (12824619202840246318279476693590606641082889829521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12824619202840246318279476693590606641082889829521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12824619202840246318279476693590606641082889829521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8840265013200033583805303444684491954130943121 : Int) * 12824619202840246318279476693590606641082889829521 = (8840265013200033583805303444684491954130943121 : Int) * 12824619202840246318279476693590606641082889829521 := rfl
  have hBridge19 : (q11EdgeS001G032082E0LogP1 * (q11EdgeS001G032082E0LogY ^ 2)) = q11EdgeS001G032082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 1 q11EdgeS001G032082E0LogP1 q11EdgeS001G032082E0LogP2 q11EdgeS001G032082E0LogP1_exact hBridge19
theorem q11EdgeS001G032082E0LogP3_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G032082E0LogP3 := by
  have hBridge1 : q11EdgeS001G032082E0LogP3 = N3.frac (831185439423204035170610076763264710784819895215527537160212177217081) (45926856194818794155722202910097707460217227265315678322127921836070528569) := rfl
  have hBridge2 : q11EdgeS001G032082E0LogP2 = N3.frac (8840265013200033583805303444684491954130943121) (12824619202840246318279476693590606641082889829521) := rfl
  have hBridge3 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt4 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge8 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge10 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge9.trans hBridge8
  have hInt11 : (12824619202840246318279476693590606641082889829521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (45926856194818794155722202910097707460217227265315678322127921836070528569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8840265013200033583805303444684491954130943121 : Int) * (94022683503503736062761 : Int) * (45926856194818794155722202910097707460217227265315678322127921836070528569 : Int) = (831185439423204035170610076763264710784819895215527537160212177217081 : Int) * 12824619202840246318279476693590606641082889829521 * 3581147749373131675157289 := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogP2 * (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (831185439423204035170610076763264710784819895215527537160212177217081) (45926856194818794155722202910097707460217227265315678322127921836070528569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (45926856194818794155722202910097707460217227265315678322127921836070528569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (45926856194818794155722202910097707460217227265315678322127921836070528569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (831185439423204035170610076763264710784819895215527537160212177217081 : Int) * 45926856194818794155722202910097707460217227265315678322127921836070528569 = (831185439423204035170610076763264710784819895215527537160212177217081 : Int) * 45926856194818794155722202910097707460217227265315678322127921836070528569 := rfl
  have hBridge19 : (q11EdgeS001G032082E0LogP2 * (q11EdgeS001G032082E0LogY ^ 2)) = q11EdgeS001G032082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 2 q11EdgeS001G032082E0LogP2 q11EdgeS001G032082E0LogP3 q11EdgeS001G032082E0LogP2_exact hBridge19
theorem q11EdgeS001G032082E0LogP4_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G032082E0LogP4 := by
  have hBridge1 : q11EdgeS001G032082E0LogP4 = N3.frac (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641) (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441) := rfl
  have hBridge2 : q11EdgeS001G032082E0LogP3 = N3.frac (831185439423204035170610076763264710784819895215527537160212177217081) (45926856194818794155722202910097707460217227265315678322127921836070528569) := rfl
  have hBridge3 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt4 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge8 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge10 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge9.trans hBridge8
  have hInt11 : (45926856194818794155722202910097707460217227265315678322127921836070528569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (831185439423204035170610076763264710784819895215527537160212177217081 : Int) * (94022683503503736062761 : Int) * (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 : Int) = (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641 : Int) * 45926856194818794155722202910097707460217227265315678322127921836070528569 * 3581147749373131675157289 := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogP3 * (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641) (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641 : Int) * 164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 = (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641 : Int) * 164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 := rfl
  have hBridge19 : (q11EdgeS001G032082E0LogP3 * (q11EdgeS001G032082E0LogY ^ 2)) = q11EdgeS001G032082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 3 q11EdgeS001G032082E0LogP3 q11EdgeS001G032082E0LogP4 q11EdgeS001G032082E0LogP3_exact hBridge19
theorem q11EdgeS001G032082E0LogP5_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G032082E0LogP5 := by
  have hBridge1 : q11EdgeS001G032082E0LogP5 = N3.frac (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801) (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449) := rfl
  have hBridge2 : q11EdgeS001G032082E0LogP4 = N3.frac (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641) (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441) := rfl
  have hBridge3 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt4 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge8 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge10 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge9.trans hBridge8
  have hInt11 : (164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (78150285503608589953718068326435383448101030684798328145898071365888814589529442968937220641 : Int) * (94022683503503736062761 : Int) * (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 : Int) = (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801 : Int) * 164470857697858794940339574689649344161711452044023875379769520088722939156685791621760020443089441 * 3581147749373131675157289 := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogP4 * (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801) (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801 : Int) * 588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 = (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801 : Int) * 588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 := rfl
  have hBridge19 : (q11EdgeS001G032082E0LogP4 * (q11EdgeS001G032082E0LogY ^ 2)) = q11EdgeS001G032082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 4 q11EdgeS001G032082E0LogP4 q11EdgeS001G032082E0LogP5 q11EdgeS001G032082E0LogP4_exact hBridge19
theorem q11EdgeS001G032082E0LogP6_exact : (q11EdgeS001G032082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G032082E0LogP6 := by
  have hBridge1 : q11EdgeS001G032082E0LogP6 = N3.frac (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561) (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761) := rfl
  have hBridge2 : q11EdgeS001G032082E0LogP5 = N3.frac (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801) (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449) := rfl
  have hBridge3 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hInt4 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge8 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge10 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge9.trans hBridge8
  have hInt11 : (588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7347899559614246534733775201509867785073032974996908282024617529168600908081451898868892052542079715373283680649801 : Int) * (94022683503503736062761 : Int) * (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 : Int) = (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561 : Int) * 588994441882155632267807810001464065014146794788048670880238371945537567324889187910241355881507968597177526150616770085449 * 3581147749373131675157289 := rfl
  have hBridge15 : (q11EdgeS001G032082E0LogP5 * (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561) (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561 : Int) * 2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 = (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561 : Int) * 2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 := rfl
  have hBridge19 : (q11EdgeS001G032082E0LogP5 * (q11EdgeS001G032082E0LogY ^ 2)) = q11EdgeS001G032082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0LogY ^ 2) 5 q11EdgeS001G032082E0LogP5 q11EdgeS001G032082E0LogP6 q11EdgeS001G032082E0LogP5_exact hBridge19
def q11EdgeS001G032082E0LogPositive : QI := ⟨((963442996137 : Rat) / 549755813888), ((481721498129 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082E0LogPositive_exact : logPos q11EdgeS001G032082E0LogArgument q11EdgeS001G032082E0LogK = q11EdgeS001G032082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G032082E0LogArgument q11EdgeS001G032082E0LogK q11EdgeS001G032082E0LogDown q11EdgeS001G032082E0LogUp q11EdgeS001G032082E0LogY q11EdgeS001G032082E0LogH0 q11EdgeS001G032082E0LogP6 q11EdgeS001G032082E0LogPositive
    q11EdgeS001G032082E0LogDown_exact q11EdgeS001G032082E0LogUp_exact q11EdgeS001G032082E0LogY_exact q11EdgeS001G032082E0LogH0_exact q11EdgeS001G032082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0LogDown = N3.frac (792880442957) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082E0LogUp = N3.frac (396440221479) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G032082E0LogY = N3.frac (-306631184819) (1892392070733) := rfl
  have hBridge7 : q11EdgeS001G032082E0LogH0 = N3.frac (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108) (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865) := rfl
  have hBridge8 : q11EdgeS001G032082E0LogP6 = N3.frac (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561) (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (792880442957 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 792880442956 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G032082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1892392070733 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1892392070732 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-306631184819 : Int) * 1 < (0 : Int) * 1892392070733 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 306631184818 rfl
  have hBridge16 : q11EdgeS001G032082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G032082E0LogY) = N3.frac (306631184819) (1892392070733) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-306631184819) (1892392070733))
  have hInt18 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-306631184819 : Int) * (228779266626461179932572755112246280878253358619493599711353569820005204626909742506176187824929216452126291493022838182016108 : Int) * (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) = (-70150857587693696699833530430987216442225091244761428669279661520133436463495875195243010897922728185524792352326153343577711174183064452 : Int) * 1892392070733 * 226762860124629918423106006850563665030446515993398738288891773199031963420082337345442922014380567909913347567987456482897865 := rfl
  have hBridge22 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0) = N3.frac (-70150857587693696699833530430987216442225091244761428669279661520133436463495875195243010897922728185524792352326153343577711174183064452) (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-70150857587693696699833530430987216442225091244761428669279661520133436463495875195243010897922728185524792352326153343577711174183064452 : Int) * (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) = (-140301715175387393399667060861974432884450182489522857338559323040266872926991750390486021795845456371049584704652306687155422348366128904 : Int) * 1 * 429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) = N3.frac (-140301715175387393399667060861974432884450182489522857338559323040266872926991750390486021795845456371049584704652306687155422348366128904) (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3991577404360101929943502992494685884957346449585052492449563833390974342204826686049540290735091260191869710196788684580818844065806530638387701711861577898813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (306631184819 : Int) * (690869234709144784698811608489282726238631647328959181201981743133780147329681041927252080994264630499828446184667906247631368237798160561 : Int) * (3991577404360101929943502992494685884957346449585052492449563833390974342204826686049540290735091260191869710196788684580818844065806530638387701711861577898813 : Int) = (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * 1892392070733 * 2109276119939565448521352934399336277097500708969143203382363500028671065337856121515501675963072774718897108001428638630773617620078839647045187761 := rfl
  have hBridge32 : ((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) = N3.frac (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459) (3991577404360101929943502992494685884957346449585052492449563833390974342204826686049540290735091260191869710196788684580818844065806530638387701711861577898813) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1892392070733 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-306631184819 : Int) * (-306631184819 : Int) * (3581147749373131675157289 : Int) = (94022683503503736062761 : Int) * 1892392070733 * 1892392070733 := rfl
  have hBridge37 : (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) = N3.frac (94022683503503736062761) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G032082E0LogY ^ 2) = (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogY) := pow_two q11EdgeS001G032082E0LogY
  have hBridge39 : (q11EdgeS001G032082E0LogY ^ 2) = N3.frac (94022683503503736062761) (3581147749373131675157289) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3581147749373131675157289 - (94022683503503736062761 : Int) * 1) * (3581147749373131675157289 : Int) = (3487125065869627939094528 : Int) * 1 * 3581147749373131675157289 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2)) = N3.frac (3487125065869627939094528) (3581147749373131675157289) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3991577404360101929943502992494685884957346449585052492449563833390974342204826686049540290735091260191869710196788684580818844065806530638387701711861577898813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3581147749373131675157289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3886778930453075429495442492555968540249737302535644760191661707946872144133916820651037195933422488393536710437903384608975603728110074407379733817298859851776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3487125065869627939094528 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * 3581147749373131675157289 * (3886778930453075429495442492555968540249737302535644760191661707946872144133916820651037195933422488393536710437903384608975603728110074407379733817298859851776 : Int) = (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * 3991577404360101929943502992494685884957346449585052492449563833390974342204826686049540290735091260191869710196788684580818844065806530638387701711861577898813 * (3487125065869627939094528 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))) = N3.frac (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459) (3886778930453075429495442492555968540249737302535644760191661707946872144133916820651037195933422488393536710437903384608975603728110074407379733817298859851776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3886778930453075429495442492555968540249737302535644760191661707946872144133916820651037195933422488393536710437903384608975603728110074407379733817298859851776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * (1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 : Int) = (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * 1 * 3886778930453075429495442492555968540249737302535644760191661707946872144133916820651037195933422488393536710437903384608975603728110074407379733817298859851776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2)))) = N3.frac (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459) (1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS001G032082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS001G032082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G032082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G032082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((396440221479 : Int) * 1099511627776 - (792880442957 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G032082E0LogUp - q11EdgeS001G032082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (792880442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (792880442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (792880442957 : Int) = (1 : Int) * 1099511627776 * (792880442957 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G032082E0LogUp - q11EdgeS001G032082E0LogDown) / q11EdgeS001G032082E0LogDown) = N3.frac (1) (792880442957) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (748204944112217020177872679817023943998074430738111616336894878779772887745778987975324660217183829015755816759296401537227803717661189323420598759830030521466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-140301715175387393399667060861974432884450182489522857338559323040266872926991750390486021795845456371049584704652306687155422348366128904 : Int) * 1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 - (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * 429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045) * (748204944112217020177872679817023943998074430738111616336894878779772887745778987975324660217183829015755816759296401537227803717661189323420598759830030521466880 : Int) = (-244624813967856461031833519495520956869049168374957592046642758864209234590510740088570995834509794658756051767719056478591168133709234686299353243320418818050371 : Int) * 429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 * 1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) = N3.frac (-244624813967856461031833519495520956869049168374957592046642758864209234590510740088570995834509794658756051767719056478591168133709234686299353243320418818050371) (748204944112217020177872679817023943998074430738111616336894878779772887745778987975324660217183829015755816759296401537227803717661189323420598759830030521466880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G032082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (748204944112217020177872679817023943998074430738111616336894878779772887745778987975324660217183829015755816759296401537227803717661189323420598759830030521466880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (71354383860799505250727909070684809112365191530047570832910049322106636786058329389126268407553084279609281230859413293574123737112158710805950046523097088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-244624813967856461031833519495520956869049168374957592046642758864209234590510740088570995834509794658756051767719056478591168133709234686299353243320418818050371 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 748204944112217020177872679817023943998074430738111616336894878779772887745778987975324660217183829015755816759296401537227803717661189323420598759830030521466880) * (71354383860799505250727909070684809112365191530047570832910049322106636786058329389126268407553084279609281230859413293574123737112158710805950046523097088000000000000000000000 : Int) = (125048029757435567763880422110288255852327710410311028064382860259613876818451591325366312673579077614964301755330915660919715563745018485062536945282699790951635335751455111213 : Int) * 748204944112217020177872679817023943998074430738111616336894878779772887745778987975324660217183829015755816759296401537227803717661189323420598759830030521466880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogK : Rat) * L2.lo)) = N3.frac (125048029757435567763880422110288255852327710410311028064382860259613876818451591325366312673579077614964301755330915660919715563745018485062536945282699790951635335751455111213) (71354383860799505250727909070684809112365191530047570832910049322106636786058329389126268407553084279609281230859413293574123737112158710805950046523097088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-140301715175387393399667060861974432884450182489522857338559323040266872926991750390486021795845456371049584704652306687155422348366128904 : Int) * 1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 + (211842051993860864186411265572339921010022041349788510382051774447917924597960476891515720800154715193787640629844500164755218855106134112598227723459 : Int) * 429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045) * (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 : Int) = (-81541604601579360332186884690661427459449143065746873402435201956676456088537979382713809542680896547545640356167524397870301002282572055955876658873261156995647 : Int) * 429124238436586045779986442337509057755216461892353240909065435855844289007584323126501389531851874511357449602779732275040815947894685045 * 1943389465226537714747721246277984270124868651267822380095830853973436072066958410325518597966711244196768355218951692304487801864055037203689866908649429925888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) = N3.frac (-81541604601579360332186884690661427459449143065746873402435201956676456088537979382713809542680896547545640356167524397870301002282572055955876658873261156995647) (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (792880442957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-81541604601579360332186884690661427459449143065746873402435201956676456088537979382713809542680896547545640356167524397870301002282572055955876658873261156995647 : Int) * 792880442957 + (1 : Int) * 249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960) * (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 : Int) = (-81541604601264808938905853311629534026930659234764485370054873433210379014289473869454127927527297411300245488738391388528876850250497648436070721837229961122367 : Int) * 249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 * 792880442957 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogUp - q11EdgeS001G032082E0LogDown) / q11EdgeS001G032082E0LogDown)) = N3.frac (-81541604601264808938905853311629534026930659234764485370054873433210379014289473869454127927527297411300245488738391388528876850250497648436070721837229961122367) (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G032082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (23784794620266501750242636356894936370788397176682523610970016440702212262019443129708756135851028093203093743619804431191374579037386236935316682174365696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-81541604601264808938905853311629534026930659234764485370054873433210379014289473869454127927527297411300245488738391388528876850250497648436070721837229961122367 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960) * (23784794620266501750242636356894936370788397176682523610970016440702212262019443129708756135851028093203093743619804431191374579037386236935316682174365696000000000000000000000 : Int) = (41682676591027247532308812120442237457748877888429583657736955727025389270289737745044104178596299116791705006158642323834016218278585941808451712555225202643793472750621415409 : Int) * 249401648037405673392624226605674647999358143579370538778964959593257629248592995991774886739061276338585272253098800512409267905887063107806866253276676840488960 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogUp - q11EdgeS001G032082E0LogDown) / q11EdgeS001G032082E0LogDown)) + ((q11EdgeS001G032082E0LogK : Rat) * L2.hi)) = N3.frac (41682676591027247532308812120442237457748877888429583657736955727025389270289737745044104178596299116791705006158642323834016218278585941808451712555225202643793472750621415409) (23784794620266501750242636356894936370788397176682523610970016440702212262019443129708756135851028093203093743619804431191374579037386236935316682174365696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (71354383860799505250727909070684809112365191530047570832910049322106636786058329389126268407553084279609281230859413293574123737112158710805950046523097088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1926885992274 : Int) * 71354383860799505250727909070684809112365191530047570832910049322106636786058329389126268407553084279609281230859413293574123737112158710805950046523097088000000000000000000000 ≤ (125048029757435567763880422110288255852327710410311028064382860259613876818451591325366312673579077614964301755330915660919715563745018485062536945282699790951635335751455111213 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 63121785485795102249277577590719907398445510718436169909067786348746935801729720835127537841962869590684509892365443588787708420823876205985495570647585989242697490400739852288 rfl
  have hInt115 : (125048029757435567763880422110288255852327710410311028064382860259613876818451591325366312673579077614964301755330915660919715563745018485062536945282699790951635335751455111213 : Int) * 1099511627776 < ((1926885992274 : Int)+1) * 71354383860799505250727909070684809112365191530047570832910049322106636786058329389126268407553084279609281230859413293574123737112158710805950046523097088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8232598375004403001450331479964901713919680811611400923842262973359700984328608553998730565590214688924771338493969704786415316288282504820454475875511098757302509599260147711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogK : Rat) * L2.lo))) = N3.frac (1926885992274) 1099511627776 := root129_rdn_cert (1926885992274 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (23784794620266501750242636356894936370788397176682523610970016440702212262019443129708756135851028093203093743619804431191374579037386236935316682174365696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1926885992516 : Int)-1) * 23784794620266501750242636356894936370788397176682523610970016440702212262019443129708756135851028093203093743619804431191374579037386236935316682174365696000000000000000000000 < (41682676591027247532308812120442237457748877888429583657736955727025389270289737745044104178596299116791705006158642323834016218278585941808451712555225202643793472750621415409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23288811394474167430679439748616004906736920693446376604181352998776469985136212604735819118247492412463116162519663763477461072812118678501066425608054487599652571874678800383 rfl
  have hInt119 : (41682676591027247532308812120442237457748877888429583657736955727025389270289737745044104178596299116791705006158642323834016218278585941808451712555225202643793472750621415409 : Int) * 1099511627776 ≤ (1926885992516 : Int) * 23784794620266501750242636356894936370788397176682523610970016440702212262019443129708756135851028093203093743619804431191374579037386236935316682174365696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495983225792334319563196608278931464051476483236147006788663441925742276883230524972937017603535680739977581100140667713913506225267558434250256566311208400347428125321199616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogUp - q11EdgeS001G032082E0LogDown) / q11EdgeS001G032082E0LogDown)) + ((q11EdgeS001G032082E0LogK : Rat) * L2.hi))) = N3.frac (1926885992516) 1099511627776 := root129_rup_cert (1926885992516 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G032082E0LogPositive.lo = N3.frac (963442996137) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G032082E0LogPositive.hi = N3.frac (481721498129) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1926885992274 : Int) * 549755813888 = (963442996137 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogK : Rat) * L2.lo))) = q11EdgeS001G032082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1926885992516 : Int) * 274877906944 = (481721498129 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G032082E0LogY * q11EdgeS001G032082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS001G032082E0LogY) * q11EdgeS001G032082E0LogP6) / ((1 : Rat) - (q11EdgeS001G032082E0LogY ^ 2))))) + ((q11EdgeS001G032082E0LogUp - q11EdgeS001G032082E0LogDown) / q11EdgeS001G032082E0LogDown)) + ((q11EdgeS001G032082E0LogK : Rat) * L2.hi))) = q11EdgeS001G032082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G032082E0LogValue : QI := ⟨((963442996137 : Rat) / 549755813888), ((481721498129 : Rat) / 274877906944)⟩
theorem q11EdgeS001G032082E0LogValue_exact : logI q11EdgeS001G032082E0LogArgument = q11EdgeS001G032082E0LogValue := by
  refine q11LogI082_exact q11EdgeS001G032082E0LogArgument q11EdgeS001G032082E0LogK q11EdgeS001G032082E0LogPositive q11EdgeS001G032082E0LogValue q11EdgeS001G032082E0LogK_exact q11EdgeS001G032082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0LogArgument = N3.frac (145119254439701527686170180492157655888777841) (25155165114707730163477834798061346025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25155165114707730163477834798061346025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25155165114707730163477834798061346024999999 rfl
  have hInt7 : (0 : Int) * 25155165114707730163477834798061346025000000 < (145119254439701527686170180492157655888777841 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145119254439701527686170180492157655888777840 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G032082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082E0LogPositive.lo = N3.frac (963442996137) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G032082E0LogPositive.hi = N3.frac (481721498129) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G032082E0LogValue.lo = N3.frac (963442996137) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G032082E0LogValue.hi = N3.frac (481721498129) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (963442996137 : Int) * 549755813888 = (963442996137 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G032082E0LogPositive.lo = q11EdgeS001G032082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (481721498129 : Int) * 274877906944 = (481721498129 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G032082E0LogPositive.hi = q11EdgeS001G032082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G032082E0AtanMagnitude : Rat := ((12029673025045292181529 : Rat) / 637354964050000000000)
def q11EdgeS001G032082E0AtanReduced : Rat := ((637354964050000000000 : Rat) / 12029673025045292181529)
def q11EdgeS001G032082E0AtanRatio : Rat := ((637354964050000000000 : Rat) / 12029673025045292181529)
def q11EdgeS001G032082E0AtanDown : Rat := ((58254217927 : Rat) / 1099511627776)
def q11EdgeS001G032082E0AtanUp : Rat := ((7281777241 : Rat) / 137438953472)
def q11EdgeS001G032082E0AtanIndex : Nat := 0
theorem q11EdgeS001G032082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G032082E0AtanArgument = q11EdgeS001G032082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS001G032082E0AtanArgument = N3.frac (12029673025045292181529) (637354964050000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (0 : Int) * 637354964050000000000 ≤ (12029673025045292181529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029673025045292181529 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G032082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G032082E0AtanMagnitude = N3.frac (12029673025045292181529) (637354964050000000000) := rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029673025045292181529 : Int) * 637354964050000000000 = (12029673025045292181529 : Int) * 637354964050000000000 := rfl
  have hBridge11 : q11EdgeS001G032082E0AtanArgument = q11EdgeS001G032082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G032082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS001G032082E0AtanMagnitude = q11EdgeS001G032082E0AtanReduced := by
  have hBridge1 : q11EdgeS001G032082E0AtanMagnitude = N3.frac (12029673025045292181529) (637354964050000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt5 : (1 : Int) * 637354964050000000000 < (12029673025045292181529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11392318060995292181528 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (637354964050000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 637354964050000000000 * (12029673025045292181529 : Int) = (637354964050000000000 : Int) * 1 * (12029673025045292181529 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G032082E0AtanMagnitude) = N3.frac (637354964050000000000) (12029673025045292181529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G032082E0AtanReduced = N3.frac (637354964050000000000) (12029673025045292181529) := rfl
  have hInt14 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (637354964050000000000 : Int) * 12029673025045292181529 = (637354964050000000000 : Int) * 12029673025045292181529 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G032082E0AtanMagnitude) = q11EdgeS001G032082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G032082E0AtanIndex_exact : atIdx q11EdgeS001G032082E0AtanReduced = q11EdgeS001G032082E0AtanIndex := by
  have hBridge1 : q11EdgeS001G032082E0AtanReduced = N3.frac (637354964050000000000) (12029673025045292181529) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12029673025045292181529 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12029673025045292181528 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (637354964050000000000 : Int) * 8 < (1 : Int) * 12029673025045292181529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6930833312645292181528 rfl
  have hBridge13 : q11EdgeS001G032082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G032082E0AtanIndex]
theorem q11EdgeS001G032082E0AtanRatio_exact : (q11EdgeS001G032082E0AtanReduced - (q11EdgeS001G032082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS001G032082E0AtanReduced * ((q11EdgeS001G032082E0AtanIndex : Rat) / 4)) = q11EdgeS001G032082E0AtanRatio := by
  have hBridge1 : q11EdgeS001G032082E0AtanReduced = N3.frac (637354964050000000000) (12029673025045292181529) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G032082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G032082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G032082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((637354964050000000000 : Int) * 1 - (0 : Int) * 12029673025045292181529) * (12029673025045292181529 : Int) = (637354964050000000000 : Int) * 12029673025045292181529 * 1 := rfl
  have hBridge16 : (q11EdgeS001G032082E0AtanReduced - ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (637354964050000000000) (12029673025045292181529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (637354964050000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12029673025045292181529 * 1 := rfl
  have hBridge22 : (q11EdgeS001G032082E0AtanReduced * ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G032082E0AtanReduced * ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (637354964050000000000 : Int) * 1 * (12029673025045292181529 : Int) = (637354964050000000000 : Int) * 12029673025045292181529 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082E0AtanReduced - ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082E0AtanReduced * ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (637354964050000000000) (12029673025045292181529) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G032082E0AtanRatio = N3.frac (637354964050000000000) (12029673025045292181529) := rfl
  have hInt35 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12029673025045292181529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (637354964050000000000 : Int) * 12029673025045292181529 = (637354964050000000000 : Int) * 12029673025045292181529 := rfl
  have hBridge38 : ((q11EdgeS001G032082E0AtanReduced - ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G032082E0AtanReduced * ((q11EdgeS001G032082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G032082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G032082E0AtanDown_exact : rdn q11EdgeS001G032082E0AtanRatio = q11EdgeS001G032082E0AtanDown := by
  have hBridge1 : q11EdgeS001G032082E0AtanRatio = N3.frac (637354964050000000000) (12029673025045292181529) := rfl
  have hInt2 : 0 < (12029673025045292181529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (58254217927 : Int) * 12029673025045292181529 ≤ (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2187681664620389929617 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 < ((58254217927 : Int)+1) * 12029673025045292181529 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9841991360424902251911 rfl
  have hBridge5 : (rdn q11EdgeS001G032082E0AtanRatio) = N3.frac (58254217927) 1099511627776 := root129_rdn_cert (58254217927 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58254217927 : Int) * 1099511627776 = (58254217927 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G032082E0AtanRatio) = q11EdgeS001G032082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G032082E0AtanUp_exact : rup q11EdgeS001G032082E0AtanRatio = q11EdgeS001G032082E0AtanUp := by
  have hBridge1 : q11EdgeS001G032082E0AtanRatio = N3.frac (637354964050000000000) (12029673025045292181529) := rfl
  have hInt2 : 0 < (12029673025045292181529 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((58254217928 : Int)-1) * 12029673025045292181529 < (637354964050000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2187681664620389929616 rfl
  have hInt4 : (637354964050000000000 : Int) * 1099511627776 ≤ (58254217928 : Int) * 12029673025045292181529 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9841991360424902251912 rfl
  have hBridge5 : (rup q11EdgeS001G032082E0AtanRatio) = N3.frac (58254217928) 1099511627776 := root129_rup_cert (58254217928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G032082E0AtanUp = N3.frac (7281777241) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (58254217928 : Int) * 137438953472 = (7281777241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G032082E0AtanRatio) = q11EdgeS001G032082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G032082E0AtanH0 : Rat := ((8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G032082E0AtanH1 : Rat := ((2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G032082E0AtanH2 : Rat := ((1221975319771606880288841508444783223605223827864448825489541447428630267413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G032082E0AtanH3 : Rat := ((144373490886678219189971934150362708335841104671199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G032082E0AtanH4 : Rat := ((13267642030604343248171975 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G032082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G032082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G032082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G032082E0AtanP1 : Rat := ((3393553906286408177329 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G032082E0AtanP2 : Rat := ((11516208114871740013852366838188919909574241 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G032082E0AtanP3 : Rat := ((39080873033830226188947047707059092722875203565199663861218582289 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G032082E0AtanP4 : Rat := ((132623049345037715838410129411862853782003726082883539723564040187073455396257890726081 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G032082E0AtanP5 : Rat := ((450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G032082E0AtanP6 : Rat := ((1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G032082E0AtanH6_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 6 0 = q11EdgeS001G032082E0AtanH6 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G032082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G032082E0AtanH5_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 5 1 = q11EdgeS001G032082E0AtanH5 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-3393553906286408177329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH6)) = q11EdgeS001G032082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E0AtanDown ^ 2) 5 0 q11EdgeS001G032082E0AtanH6 q11EdgeS001G032082E0AtanH5 q11EdgeS001G032082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_2e56ecebbe9b6b32 : q11EdgeS001G032082E0AtanH4 = N3.frac (13267642030604343248171975) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanH4_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 4 2 = q11EdgeS001G032082E0AtanH4 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH4 = N3.frac (13267642030604343248171975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e56ecebbe9b6b32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3393553906286408177329 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3393553906286408177329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH5) = N3.frac (-3393553906286408177329) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3393553906286408177329 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13267642030604343248171975 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH5)) = N3.frac (13267642030604343248171975) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13267642030604343248171975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13267642030604343248171975 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH5)) = q11EdgeS001G032082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E0AtanDown ^ 2) 4 1 q11EdgeS001G032082E0AtanH5 q11EdgeS001G032082E0AtanH4 q11EdgeS001G032082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_51dbe63671fd1f10 : q11EdgeS001G032082E0AtanH3 = N3.frac (144373490886678219189971934150362708335841104671199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanH3_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 3 3 = q11EdgeS001G032082E0AtanH3 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH3 = N3.frac (144373490886678219189971934150362708335841104671199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51dbe63671fd1f10
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E0AtanH4 = N3.frac (13267642030604343248171975) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_2e56ecebbe9b6b32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3393553906286408177329 : Int) * (13267642030604343248171975 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-45024458440167101741837755507044372870888154775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH4) = N3.frac (-45024458440167101741837755507044372870888154775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-45024458440167101741837755507044372870888154775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144373490886678219189971934150362708335841104671199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH4)) = N3.frac (144373490886678219189971934150362708335841104671199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144373490886678219189971934150362708335841104671199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144373490886678219189971934150362708335841104671199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH4)) = q11EdgeS001G032082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E0AtanDown ^ 2) 3 2 q11EdgeS001G032082E0AtanH4 q11EdgeS001G032082E0AtanH3 q11EdgeS001G032082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_91cbc7cbb41c7f93 : q11EdgeS001G032082E0AtanH2 = N3.frac (1221975319771606880288841508444783223605223827864448825489541447428630267413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanH2_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 2 4 = q11EdgeS001G032082E0AtanH2 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH2 = N3.frac (1221975319771606880288841508444783223605223827864448825489541447428630267413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91cbc7cbb41c7f93
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E0AtanH3 = N3.frac (144373490886678219189971934150362708335841104671199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_51dbe63671fd1f10
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3393553906286408177329 : Int) * (144373490886678219189971934150362708335841104671199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-489939223962692022476731914011861572644502534071022497746330013431047471 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH3) = N3.frac (-489939223962692022476731914011861572644502534071022497746330013431047471) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-489939223962692022476731914011861572644502534071022497746330013431047471 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1221975319771606880288841508444783223605223827864448825489541447428630267413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH3)) = N3.frac (1221975319771606880288841508444783223605223827864448825489541447428630267413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1221975319771606880288841508444783223605223827864448825489541447428630267413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1221975319771606880288841508444783223605223827864448825489541447428630267413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH3)) = q11EdgeS001G032082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E0AtanDown ^ 2) 2 3 q11EdgeS001G032082E0AtanH3 q11EdgeS001G032082E0AtanH2 q11EdgeS001G032082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c1852dff6636c143 : q11EdgeS001G032082E0AtanH1 = N3.frac (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanH1_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 1 5 = q11EdgeS001G032082E0AtanH1 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH1 = N3.frac (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1852dff6636c143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E0AtanH2 = N3.frac (1221975319771606880288841508444783223605223827864448825489541447428630267413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_91cbc7cbb41c7f93
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3393553906286408177329 : Int) * (1221975319771606880288841508444783223605223827864448825489541447428630267413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-4146839119796519280577480372346769087279408047564961155058882971655976262319245133878799194079877 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH2) = N3.frac (-4146839119796519280577480372346769087279408047564961155058882971655976262319245133878799194079877) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-4146839119796519280577480372346769087279408047564961155058882971655976262319245133878799194079877 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH2)) = N3.frac (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH2)) = q11EdgeS001G032082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E0AtanDown ^ 2) 1 4 q11EdgeS001G032082E0AtanH2 q11EdgeS001G032082E0AtanH1 q11EdgeS001G032082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_91205367daf416de : q11EdgeS001G032082E0AtanH0 = N3.frac (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanH0_exact : hsum (-q11EdgeS001G032082E0AtanDown ^ 2) 0 6 = q11EdgeS001G032082E0AtanH0 := by
  have hBridge1 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge8 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (-3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G032082E0AtanH0 = N3.frac (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91205367daf416de
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G032082E0AtanH1 = N3.frac (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1852dff6636c143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3393553906286408177329 : Int) * (2462918187368854625885672590253485923278844315274368988133774174063007807014320590142642411217665403 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-8358045635609416387375251091714140353968693606640082873129922055355440324021020289025258193372996501668379369559812248587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH1) = N3.frac (-8358045635609416387375251091714140353968693606640082873129922055355440324021020289025258193372996501668379369559812248587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-8358045635609416387375251091714140353968693606640082873129922055355440324021020289025258193372996501668379369559812248587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH1)) = N3.frac (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G032082E0AtanDown ^ 2)) * q11EdgeS001G032082E0AtanH1)) = q11EdgeS001G032082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G032082E0AtanDown ^ 2) 0 5 q11EdgeS001G032082E0AtanH1 q11EdgeS001G032082E0AtanH0 q11EdgeS001G032082E0AtanH1_exact hBridge33
theorem q11EdgeS001G032082E0AtanP0_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G032082E0AtanP0 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G032082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_684306ce23aac9c3 : q11EdgeS001G032082E0AtanP1 = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanP1_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G032082E0AtanP1 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP1 = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_684306ce23aac9c3
  have hBridge2 : q11EdgeS001G032082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge10 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3393553906286408177329 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0AtanP0 * (q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3393553906286408177329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3393553906286408177329 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E0AtanP0 * (q11EdgeS001G032082E0AtanDown ^ 2)) = q11EdgeS001G032082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0AtanDown ^ 2) 0 q11EdgeS001G032082E0AtanP0 q11EdgeS001G032082E0AtanP1 q11EdgeS001G032082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6ec5787e0097572e : q11EdgeS001G032082E0AtanP2 = N3.frac (11516208114871740013852366838188919909574241) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanP2_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G032082E0AtanP2 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP2 = N3.frac (11516208114871740013852366838188919909574241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ec5787e0097572e
  have hBridge2 : q11EdgeS001G032082E0AtanP1 = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_684306ce23aac9c3
  have hBridge3 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge10 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3393553906286408177329 : Int) * (3393553906286408177329 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (11516208114871740013852366838188919909574241 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0AtanP1 * (q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (11516208114871740013852366838188919909574241) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11516208114871740013852366838188919909574241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (11516208114871740013852366838188919909574241 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E0AtanP1 * (q11EdgeS001G032082E0AtanDown ^ 2)) = q11EdgeS001G032082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0AtanDown ^ 2) 1 q11EdgeS001G032082E0AtanP1 q11EdgeS001G032082E0AtanP2 q11EdgeS001G032082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_97fb20fe31c58e32 : q11EdgeS001G032082E0AtanP3 = N3.frac (39080873033830226188947047707059092722875203565199663861218582289) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanP3_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G032082E0AtanP3 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP3 = N3.frac (39080873033830226188947047707059092722875203565199663861218582289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97fb20fe31c58e32
  have hBridge2 : q11EdgeS001G032082E0AtanP2 = N3.frac (11516208114871740013852366838188919909574241) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_6ec5787e0097572e
  have hBridge3 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge10 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11516208114871740013852366838188919909574241 : Int) * (3393553906286408177329 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (39080873033830226188947047707059092722875203565199663861218582289 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0AtanP2 * (q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (39080873033830226188947047707059092722875203565199663861218582289) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (39080873033830226188947047707059092722875203565199663861218582289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (39080873033830226188947047707059092722875203565199663861218582289 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E0AtanP2 * (q11EdgeS001G032082E0AtanDown ^ 2)) = q11EdgeS001G032082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0AtanDown ^ 2) 2 q11EdgeS001G032082E0AtanP2 q11EdgeS001G032082E0AtanP3 q11EdgeS001G032082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_58cd0457976ca95c : q11EdgeS001G032082E0AtanP4 = N3.frac (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanP4_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G032082E0AtanP4 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP4 = N3.frac (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58cd0457976ca95c
  have hBridge2 : q11EdgeS001G032082E0AtanP3 = N3.frac (39080873033830226188947047707059092722875203565199663861218582289) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_97fb20fe31c58e32
  have hBridge3 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge10 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (39080873033830226188947047707059092722875203565199663861218582289 : Int) * (3393553906286408177329 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0AtanP3 * (q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E0AtanP3 * (q11EdgeS001G032082E0AtanDown ^ 2)) = q11EdgeS001G032082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0AtanDown ^ 2) 3 q11EdgeS001G032082E0AtanP3 q11EdgeS001G032082E0AtanP4 q11EdgeS001G032082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5395a1a029580ff2 : q11EdgeS001G032082E0AtanP5 = N3.frac (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanP5_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G032082E0AtanP5 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP5 = N3.frac (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5395a1a029580ff2
  have hBridge2 : q11EdgeS001G032082E0AtanP4 = N3.frac (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58cd0457976ca95c
  have hBridge3 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge10 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (132623049345037715838410129411862853782003726082883539723564040187073455396257890726081 : Int) * (3393553906286408177329 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0AtanP4 * (q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E0AtanP4 * (q11EdgeS001G032082E0AtanDown ^ 2)) = q11EdgeS001G032082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0AtanDown ^ 2) 4 q11EdgeS001G032082E0AtanP4 q11EdgeS001G032082E0AtanP5 q11EdgeS001G032082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3ae815dbb966783c : q11EdgeS001G032082E0AtanP6 = N3.frac (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanP6_exact : (q11EdgeS001G032082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G032082E0AtanP6 := by
  have hBridge1 : q11EdgeS001G032082E0AtanP6 = N3.frac (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ae815dbb966783c
  have hBridge2 : q11EdgeS001G032082E0AtanP5 = N3.frac (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5395a1a029580ff2
  have hBridge3 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (58254217927 : Int) * (58254217927 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3393553906286408177329 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G032082E0AtanDown ^ 2) = (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanDown) := pow_two q11EdgeS001G032082E0AtanDown
  have hBridge10 : (q11EdgeS001G032082E0AtanDown ^ 2) = N3.frac (3393553906286408177329) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450063467168467808135481038919633150442248271857347637460892160214785840530674759403493555552476911613217649 : Int) * (3393553906286408177329 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G032082E0AtanP5 * (q11EdgeS001G032082E0AtanDown ^ 2)) = N3.frac (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G032082E0AtanP5 * (q11EdgeS001G032082E0AtanDown ^ 2)) = q11EdgeS001G032082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G032082E0AtanDown ^ 2) 5 q11EdgeS001G032082E0AtanP5 q11EdgeS001G032082E0AtanP6 q11EdgeS001G032082E0AtanP5_exact hBridge19
def q11EdgeS001G032082E0AtanSeries : QI := ⟨((8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Rat) / (45045 * 2 ^ 520)), ((8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082E0AtanShifted : QI := ⟨((8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Rat) / (45045 * 2 ^ 520)), ((8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G032082E0AtanPositive : QI := ⟨((4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G032082E0AtanValue : QI := ⟨((1668909024751 : Rat) / 1099511627776), ((1668909024753 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5e37bdcaff73a4e8 : q11EdgeS001G032082E0AtanSeries.lo = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3cb5b3118dc52837 : q11EdgeS001G032082E0AtanSeries.hi = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanSeries_exact : atser q11EdgeS001G032082E0AtanRatio = q11EdgeS001G032082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G032082E0AtanRatio q11EdgeS001G032082E0AtanDown q11EdgeS001G032082E0AtanUp q11EdgeS001G032082E0AtanH0 q11EdgeS001G032082E0AtanP6 q11EdgeS001G032082E0AtanSeries
    q11EdgeS001G032082E0AtanDown_exact q11EdgeS001G032082E0AtanUp_exact q11EdgeS001G032082E0AtanH0_exact q11EdgeS001G032082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0AtanDown = N3.frac (58254217927) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G032082E0AtanUp = N3.frac (7281777241) (137438953472) := rfl
  have hBridge6 : q11EdgeS001G032082E0AtanH0 = N3.frac (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_91205367daf416de
  have hBridge7 : q11EdgeS001G032082E0AtanP6 = N3.frac (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_3ae815dbb966783c
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (58254217927 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58254217927 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G032082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (58254217927 : Int) * (8939137781935528846770384679898722004198461878546619389085104748357988569964333719102695890922304589423736111516010252299253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (520742480428351701303756979272442287921367407231056571920887297160468761566077383089962849322995352577362582786793235587006937081308531 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanH0) = N3.frac (520742480428351701303756979272442287921367407231056571920887297160468761566077383089962849322995352577362582786793235587006937081308531) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (58254217927 : Int) * (1527314637086358547647511354324353900021988692314742327724845534883162693211706704331803597446196203900634033858583693875064479521 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) = N3.frac (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) / (13 : Rat)) = N3.frac (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((520742480428351701303756979272442287921367407231056571920887297160468761566077383089962849322995352577362582786793235587006937081308531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanH0) - ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) / (13 : Rat))) = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((520742480428351701303756979272442287921367407231056571920887297160468761566077383089962849322995352577362582786793235587006937081308531 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (88972519711925647153517339614017825935353299374032749634134405881496640013351005901751841682593294319227662461871031202566661301193162572967 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8184007389480001248174344447859439870388926236371211126218837572572353479215399666326968389359692273554512178478719026387244692465041851952468938258484168767583 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanH0) + ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) / (13 : Rat))) = N3.frac (8184007389480001248174344447859439870388926236371211126218837572572353479215399666326968389359692273554512178478719026387244692465041851952468938258484168767583) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((7281777241 : Int) * 1099511627776 - (58254217927 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G032082E0AtanUp - q11EdgeS001G032082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((8184007389480001248174344447859439870388926236371211126218837572572353479215399666326968389359692273554512178478719026387244692465041851952468938258484168767583 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanH0) + ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G032082E0AtanUp - q11EdgeS001G032082E0AtanDown)) = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G032082E0AtanSeries.lo = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e37bdcaff73a4e8
  have hBridge52 : q11EdgeS001G032082E0AtanSeries.hi = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cb5b3118dc52837
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanH0) - ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) / (13 : Rat))) = q11EdgeS001G032082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanH0) + ((q11EdgeS001G032082E0AtanDown * q11EdgeS001G032082E0AtanP6) / (13 : Rat))) + (q11EdgeS001G032082E0AtanUp - q11EdgeS001G032082E0AtanDown)) = q11EdgeS001G032082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_db5233cbec5bac31 : q11EdgeS001G032082E0AtanShifted.lo = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_abdd2a504295e956 : q11EdgeS001G032082E0AtanShifted.hi = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanShifted_exact : atanS q11EdgeS001G032082E0AtanReduced = q11EdgeS001G032082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G032082E0AtanReduced q11EdgeS001G032082E0AtanRatio q11EdgeS001G032082E0AtanIndex q11EdgeS001G032082E0AtanSeries q11EdgeS001G032082E0AtanShifted
    q11EdgeS001G032082E0AtanIndex_exact q11EdgeS001G032082E0AtanRatio_exact q11EdgeS001G032082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0AtanSeries.lo = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5e37bdcaff73a4e8
  have hBridge5 : q11EdgeS001G032082E0AtanSeries.hi = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3cb5b3118dc52837
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G032082E0AtanSeries.lo) = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G032082E0AtanSeries.hi) = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G032082E0AtanShifted.lo = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db5233cbec5bac31
  have hBridge17 : q11EdgeS001G032082E0AtanShifted.hi = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abdd2a504295e956
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G032082E0AtanSeries.lo) = q11EdgeS001G032082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G032082E0AtanSeries.hi) = q11EdgeS001G032082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G032082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_80e9985b9f60768d : q11EdgeS001G032082E0AtanPositive.lo = N3.frac (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ccd2825addf6ad8e : q11EdgeS001G032082E0AtanPositive.hi = N3.frac (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G032082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G032082E0AtanPositive_exact : atanP q11EdgeS001G032082E0AtanMagnitude = q11EdgeS001G032082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G032082E0AtanMagnitude q11EdgeS001G032082E0AtanReduced q11EdgeS001G032082E0AtanShifted q11EdgeS001G032082E0AtanPositive
    q11EdgeS001G032082E0AtanReduced_exact q11EdgeS001G032082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0AtanMagnitude = N3.frac (12029673025045292181529) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (1 : Int) * 637354964050000000000 < (12029673025045292181529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11392318060995292181528 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G032082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G032082E0AtanShifted.lo = N3.frac (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_db5233cbec5bac31
  have hBridge24 : q11EdgeS001G032082E0AtanShifted.hi = N3.frac (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_abdd2a504295e956
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8184007389620620411623328317922023917604959412613656729555181198062804204461724536302104731718011461967007174319613430499608453793367306016942479070106009745503 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082E0AtanShifted.hi) = N3.frac (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (8184007389480000631594782844214705096513762711227677394220472910525398514663966907555253096837221374414249318107189394139543831698795618165506120989867538106273 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082E0AtanShifted.lo) = N3.frac (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G032082E0AtanPositive.lo = N3.frac (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80e9985b9f60768d
  have hBridge46 : q11EdgeS001G032082E0AtanPositive.hi = N3.frac (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccd2825addf6ad8e
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G032082E0AtanShifted.hi) = q11EdgeS001G032082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G032082E0AtanShifted.lo) = q11EdgeS001G032082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G032082E0AtanValue_exact : atanI q11EdgeS001G032082E0AtanArgument = q11EdgeS001G032082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G032082E0AtanArgument q11EdgeS001G032082E0AtanMagnitude q11EdgeS001G032082E0AtanPositive q11EdgeS001G032082E0AtanValue
    q11EdgeS001G032082E0AtanMagnitude_exact q11EdgeS001G032082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0AtanArgument = N3.frac (12029673025045292181529) (637354964050000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (637354964050000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 637354964049999999999 rfl
  have hInt7 : (0 : Int) * 637354964050000000000 ≤ (12029673025045292181529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029673025045292181529 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G032082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G032082E0AtanPositive.lo = N3.frac (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_80e9985b9f60768d
  have hBridge10 : q11EdgeS001G032082E0AtanPositive.hi = N3.frac (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ccd2825addf6ad8e
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1668909024751 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1178258610232851213810754282829704911674925752747447338206019695786127179390817043610933317086438278663417740575580667739101746722427862687680612711854127040112748749737951232 rfl
  have hInt13 : (4476177042636896512542915863063885814783619117935203199273723816140515477108040860453703139694892107634695610440361683516376431360352956976300238971564777888421734465228030557 : Int) * 1099511627776 < ((1668909024751 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1770738988420782996884128315042279164557047066532749730639477497731679757790154262883404709089968776513816073154938200233102079699760287914063057793414711359887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G032082E0AtanPositive.lo) = N3.frac (1668909024751) 1099511627776 := root129_rdn_cert (1668909024751 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1668909024753 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1178271557055744725894244972944230848790250510648632351129763453017673090091037640759555917306138676646139946676339216874605861176387631850398913317441103545878453218101428223 rfl
  have hInt17 : (4476177042639578622009499258072140383028926964102243694745954013480046301201157461349477668515333518266302849281350073245541420888267859205173334635662689001980951780156718499 : Int) * 1099511627776 ≤ (1668909024753 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1770726041597889484800637624927753227441722308631564717715733740500133847089933665734782108870268378531093867054179651097597965245800518751344757187827734854121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G032082E0AtanPositive.hi) = N3.frac (1668909024753) 1099511627776 := root129_rup_cert (1668909024753 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G032082E0AtanValue.lo = N3.frac (1668909024751) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G032082E0AtanValue.hi = N3.frac (1668909024753) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1668909024751 : Int) * 1099511627776 = (1668909024751 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G032082E0AtanPositive.lo) = q11EdgeS001G032082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1668909024753 : Int) * 1099511627776 = (1668909024753 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G032082E0AtanPositive.hi) = q11EdgeS001G032082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G032082E0 : EV := ⟨⟨((-114280640437 : Rat) / 1099511627776), ((-114280640145 : Rat) / 1099511627776)⟩, ⟨((963442996137 : Rat) / 1099511627776), ((481721498129 : Rat) / 549755813888)⟩, ⟨((1668909024751 : Rat) / 1099511627776), ((1668909024753 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G032082E0AtU_exact : edge q11EdgeS001G032082E0U q11EdgeS001G032082Y = q11EdgeS001G032082E0 := by
  refine q11Edge082_exact q11EdgeS001G032082E0U q11EdgeS001G032082Y q11EdgeS001G032082E0LogArgument q11EdgeS001G032082E0AtanArgument q11EdgeS001G032082E0LogValue q11EdgeS001G032082E0AtanValue q11EdgeS001G032082E0
    q11EdgeS001G032082E0LogArgument_exact q11EdgeS001G032082E0AtanArgument_exact q11EdgeS001G032082E0LogValue_exact q11EdgeS001G032082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G032082E0U = N3.frac (12029673025045292181529) (5015492509685138605000) := rfl
  have hBridge5 : q11EdgeS001G032082Y = N3.frac (127470992810000000) (1003098501937027721) := rfl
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
  have hInt17 : 0 < (5015492509685138605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5015492509685138604999 rfl
  have hInt18 : (0 : Int) * 5015492509685138605000 ≤ (12029673025045292181529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12029673025045292181529 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G032082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003098501937027721 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003098501937027720 rfl
  have hInt22 : (0 : Int) * 1003098501937027721 ≤ (127470992810000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127470992810000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G032082E0LogValue.lo = N3.frac (963442996137) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G032082E0LogValue.hi = N3.frac (481721498129) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (963442996137 : Int) * (1099511627776 : Int) = (963442996137 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) = N3.frac (963442996137) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (481721498129 : Int) * (549755813888 : Int) = (481721498129 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) = N3.frac (481721498129) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G032082E0AtanValue.lo = N3.frac (1668909024751) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G032082E0AtanValue.hi = N3.frac (1668909024753) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((963442996137 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-136068631639 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) - (1 : Rat)) = N3.frac (-136068631639) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12029673025045292181529 : Int) * (-136068631639 : Int) * (5514592333422242192819727892480000 : Int) = (-1636861147582502683139596220796031 : Int) * 5015492509685138605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) - (1 : Rat))) = N3.frac (-1636861147582502683139596220796031) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (127470992810000000 : Int) * (1668909024751 : Int) * (8616550520972253426280824832 : Int) = (1662011642926397133127421875 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.lo) = N3.frac (1662011642926397133127421875) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5514592333422242192819727892480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1636861147582502683139596220796031 : Int) * 8616550520972253426280824832 + (1662011642926397133127421875 : Int) * 5514592333422242192819727892480000) * (5514592333422242192819727892480000 : Int) = (-573173696109608517938046220796031 : Int) * 5514592333422242192819727892480000 * 8616550520972253426280824832 := rfl
  have hBridge57 : ((q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.lo)) = N3.frac (-573173696109608517938046220796031) (5514592333422242192819727892480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((481721498129 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-68034315759 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) - (1 : Rat)) = N3.frac (-68034315759) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5015492509685138605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12029673025045292181529 : Int) * (-68034315759 : Int) * (2757296166711121096409863946240000 : Int) = (-818430573063456123554557933415511 : Int) * 5015492509685138605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) - (1 : Rat))) = N3.frac (-818430573063456123554557933415511) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003098501937027721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (127470992810000000 : Int) * (1668909024753 : Int) * (8616550520972253426280824832 : Int) = (1662011642928388867390078125 : Int) * 1003098501937027721 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.hi) = N3.frac (1662011642928388867390078125) (8616550520972253426280824832) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8616550520972253426280824832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2757296166711121096409863946240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-818430573063456123554557933415511 : Int) * 8616550520972253426280824832 + (1662011642928388867390078125 : Int) * 2757296166711121096409863946240000) * (2757296166711121096409863946240000 : Int) = (-286586847326371685989732933415511 : Int) * 2757296166711121096409863946240000 * 8616550520972253426280824832 := rfl
  have hBridge77 : ((q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.hi)) = N3.frac (-286586847326371685989732933415511) (2757296166711121096409863946240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5514592333422242192819727892480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-114280640437 : Int) * 5514592333422242192819727892480000 ≤ (-573173696109608517938046220796031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4602057663785651092117528923602944 rfl
  have hInt80 : (-573173696109608517938046220796031 : Int) * 1099511627776 < ((-114280640437 : Int)+1) * 5514592333422242192819727892480000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 912534669636591100702198968877055 rfl
  have hBridge81 : (rdn ((q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.lo))) = N3.frac (-114280640437) 1099511627776 := root129_rdn_cert (-114280640437 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2757296166711121096409863946240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-114280640145 : Int)-1) * 2757296166711121096409863946240000 < (-286586847326371685989732933415511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 847928360475842921869006774206463 rfl
  have hInt84 : (-286586847326371685989732933415511 : Int) * 1099511627776 ≤ (-114280640145 : Int) * 2757296166711121096409863946240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1909367806235278174540857172033536 rfl
  have hBridge85 : (rup ((q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.hi))) = N3.frac (-114280640145) 1099511627776 := root129_rup_cert (-114280640145 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G032082E0.g.lo = N3.frac (-114280640437) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-114280640437 : Int) * 1099511627776 = (-114280640437 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.lo))) = q11EdgeS001G032082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G032082E0.g.hi = N3.frac (-114280640145) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-114280640145 : Int) * 1099511627776 = (-114280640145 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G032082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS001G032082Y * q11EdgeS001G032082E0AtanValue.hi))) = q11EdgeS001G032082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G032082E0.l.lo = N3.frac (963442996137) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (963442996137 : Int) * 1099511627776 = (963442996137 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.lo) = q11EdgeS001G032082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G032082E0.l.hi = N3.frac (481721498129) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (481721498129 : Int) * 549755813888 = (481721498129 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G032082E0LogValue.hi) = q11EdgeS001G032082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G032082E0.a.lo = N3.frac (1668909024751) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1668909024751 : Int) * 1099511627776 = (1668909024751 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G032082E0AtanValue.lo = q11EdgeS001G032082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G032082E0.a.hi = N3.frac (1668909024753) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1668909024753 : Int) * 1099511627776 = (1668909024753 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G032082E0AtanValue.hi = q11EdgeS001G032082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G032082E0_exact : edge (q11EdgeS001G032082X) q11EdgeS001G032082Y = q11EdgeS001G032082E0 := by
  rw [q11EdgeS001G032082E0U_exact]
  exact q11EdgeS001G032082E0AtU_exact

end Li2Lean.P0.Q11Data
end
