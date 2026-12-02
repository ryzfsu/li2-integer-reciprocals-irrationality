/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G024.Coordinates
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
def q11EdgeS003G024082E0U : Rat := ((12014769027977344123801 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082E0LogArgument : Rat := ((147362695447574735782207118159582344414687601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082E0AtanArgument : Rat := ((12014769027977344123801 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082E0U_exact : q11EdgeS003G024082X = q11EdgeS003G024082E0U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082E0U = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12014769027977344123801 : Int) * 5114720186568947245000 = (12014769027977344123801 : Int) * 5114720186568947245000 := rfl
  have hBridge6 : q11EdgeS003G024082X = q11EdgeS003G024082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G024082E0LogArgument_exact : q11EdgeS003G024082E0U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082E0LogArgument := by
  have hBridge1 : q11EdgeS003G024082E0U = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12014769027977344123801 : Int) * (12014769027977344123801 : Int) * (26160362586895886513864876107593090025000000 : Int) = (144354674795643654544684618159582344414687601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082E0U * q11EdgeS003G024082E0U) = N3.frac (144354674795643654544684618159582344414687601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0U ^ 2) = (q11EdgeS003G024082E0U * q11EdgeS003G024082E0U) := pow_two q11EdgeS003G024082E0U
  have hBridge8 : (q11EdgeS003G024082E0U ^ 2) = N3.frac (144354674795643654544684618159582344414687601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt10 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (346872924970000000 : Int) * (346872924970000000 : Int) * (1046414503475835460554595044303723601 : Int) = (120320826077243249500900000000000000 : Int) * 1022944037313789449 * 1022944037313789449 := rfl
  have hBridge14 : (q11EdgeS003G024082Y * q11EdgeS003G024082Y) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G024082Y ^ 2) = (q11EdgeS003G024082Y * q11EdgeS003G024082Y) := pow_two q11EdgeS003G024082Y
  have hBridge16 : (q11EdgeS003G024082Y ^ 2) = N3.frac (120320826077243249500900000000000000) (1046414503475835460554595044303723601) := hBridge15.trans hBridge14
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1046414503475835460554595044303723601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144354674795643654544684618159582344414687601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (147362695447574735782207118159582344414687601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082E0U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (147362695447574735782207118159582344414687601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082E0LogArgument = N3.frac (147362695447574735782207118159582344414687601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (147362695447574735782207118159582344414687601 : Int) * 26160362586895886513864876107593090025000000 = (147362695447574735782207118159582344414687601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082E0U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082E0AtanArgument_exact : q11EdgeS003G024082E0U / q11EdgeS003G024082Y = q11EdgeS003G024082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G024082E0U = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12014769027977344123801 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (12014769027977344123801 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082E0U / q11EdgeS003G024082Y) = N3.frac (12014769027977344123801) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082E0AtanArgument = N3.frac (12014769027977344123801) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12014769027977344123801 : Int) * 1734364624850000000000 = (12014769027977344123801 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082E0U / q11EdgeS003G024082Y) = q11EdgeS003G024082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082E0LogK : Int := 3
def q11EdgeS003G024082E0LogDown : Rat := ((193550209557 : Rat) / 274877906944)
def q11EdgeS003G024082E0LogUp : Rat := ((774200838229 : Rat) / 1099511627776)
def q11EdgeS003G024082E0LogY : Rat := ((-81327697387 : Rat) / 468428116501)
theorem q11EdgeS003G024082E0LogK_exact : logRed q11EdgeS003G024082E0LogArgument = q11EdgeS003G024082E0LogK := by
  have hBridge1 : q11EdgeS003G024082E0LogArgument = N3.frac (147362695447574735782207118159582344414687601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (12662143893213072593556823940044804553072401 : Int) * 147362695447574735782207118159582344414687601 + (-71326521108067405809949638599802603224275006 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082E0LogArgument.num = (147362695447574735782207118159582344414687601 : Int) ∧ q11EdgeS003G024082E0LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (12662143893213072593556823940044804553072401) (-71326521108067405809949638599802603224275006) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 147362695447574735782207118159582344414687601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (147362695447574735782207118159582344414687601 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 147362695447574735782207118159582344414687601 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (104641450347583546055459504430372360100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (147362695447574735782207118159582344414687601 : Int) * 1 * (104641450347583546055459504430372360100000000 : Int) = (147362695447574735782207118159582344414687601 : Int) * 26160362586895886513864876107593090025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082E0LogArgument / pow2z (2 : Int)) = N3.frac (147362695447574735782207118159582344414687601) (104641450347583546055459504430372360100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (104641450347583546055459504430372360100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 104641450347583546055459504430372360099999999 rfl
  have hInt41 : (4 : Int) * 104641450347583546055459504430372360100000000 < (147362695447574735782207118159582344414687601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23522284952390023124783336757257592844062802 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G024082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G024082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 147362695447574735782207118159582344414687601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G024082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G024082E0LogDown_exact : rdn (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK) = q11EdgeS003G024082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogArgument = N3.frac (147362695447574735782207118159582344414687601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209282900695167092110919008860744720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147362695447574735782207118159582344414687601 : Int) * 1 * (209282900695167092110919008860744720200000000 : Int) = (147362695447574735782207118159582344414687601 : Int) * 26160362586895886513864876107593090025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK) = N3.frac (147362695447574735782207118159582344414687601) (209282900695167092110919008860744720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (209282900695167092110919008860744720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (774200838228 : Int) * 209282900695167092110919008860744720200000000 ≤ (147362695447574735782207118159582344414687601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 36195990512878494208831136538102332434405376 rfl
  have hInt18 : (147362695447574735782207118159582344414687601 : Int) * 1099511627776 < ((774200838228 : Int)+1) * 209282900695167092110919008860744720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173086910182288597902087872322642387765594623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK)) = N3.frac (774200838228) 1099511627776 := root129_rdn_cert (774200838228 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082E0LogDown = N3.frac (193550209557) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (774200838228 : Int) * 274877906944 = (193550209557 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK)) = q11EdgeS003G024082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082E0LogUp_exact : rup (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK) = q11EdgeS003G024082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G024082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G024082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogArgument = N3.frac (147362695447574735782207118159582344414687601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (209282900695167092110919008860744720200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (147362695447574735782207118159582344414687601 : Int) * 1 * (209282900695167092110919008860744720200000000 : Int) = (147362695447574735782207118159582344414687601 : Int) * 26160362586895886513864876107593090025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK) = N3.frac (147362695447574735782207118159582344414687601) (209282900695167092110919008860744720200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (209282900695167092110919008860744720200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((774200838229 : Int)-1) * 209282900695167092110919008860744720200000000 < (147362695447574735782207118159582344414687601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36195990512878494208831136538102332434405375 rfl
  have hInt18 : (147362695447574735782207118159582344414687601 : Int) * 1099511627776 ≤ (774200838229 : Int) * 209282900695167092110919008860744720200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 173086910182288597902087872322642387765594624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK)) = N3.frac (774200838229) 1099511627776 := root129_rup_cert (774200838229 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082E0LogUp = N3.frac (774200838229) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (774200838229 : Int) * 1099511627776 = (774200838229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082E0LogArgument / pow2z q11EdgeS003G024082E0LogK)) = q11EdgeS003G024082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082E0LogY_exact : logCoordinate q11EdgeS003G024082E0LogDown = q11EdgeS003G024082E0LogY := by
  have hBridge1 : q11EdgeS003G024082E0LogDown = N3.frac (193550209557) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((193550209557 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-81327697387 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082E0LogDown - (1 : Rat)) = N3.frac (-81327697387) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((193550209557 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (468428116501 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082E0LogDown + (1 : Rat)) = N3.frac (468428116501) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-81327697387 : Int) * 274877906944 * (468428116501 : Int) = (-81327697387 : Int) * 274877906944 * (468428116501 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082E0LogDown - (1 : Rat)) / (q11EdgeS003G024082E0LogDown + (1 : Rat))) = N3.frac (-81327697387) (468428116501) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082E0LogDown = ((q11EdgeS003G024082E0LogDown - (1 : Rat)) / (q11EdgeS003G024082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082E0LogDown = N3.frac (-81327697387) (468428116501) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt23 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-81327697387 : Int) * 468428116501 = (-81327697387 : Int) * 468428116501 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082E0LogDown = q11EdgeS003G024082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082E0LogH0 : Rat := ((1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308 : Rat) / 1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465)
def q11EdgeS003G024082E0LogH1 : Rat := ((2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347 : Rat) / 8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465)
def q11EdgeS003G024082E0LogH2 : Rat := ((7482768901188677221724972431466689977403179955117838185068458152714819168 : Rat) / 36606732712954748803136044313156524775414646659449738600372291638235788465)
def q11EdgeS003G024082E0LogH3 : Rat := ((4881089056545105660037356954497381153945002645055 : Rat) / 33366069810784354167843977326580145947891154438693)
def q11EdgeS003G024082E0LogH4 : Rat := ((2473201652875861732962932 : Rat) / 21723065132538768419817099)
def q11EdgeS003G024082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082E0LogP1 : Rat := ((6614194362271446627769 : Rat) / 219424900328674428483001)
def q11EdgeS003G024082E0LogP2 : Rat := ((43747567061903388554020948148483162041917361 : Rat) / 48147286884248707312906172188427339030145966001)
def q11EdgeS003G024082E0LogP3 : Rat := ((289354911423933427114752541767054768689871975424875133866425797609 : Rat) / 10564713625672366176951239340016313066497733523650718210785654152449001)
def q11EdgeS003G024082E0LogP4 : Rat := ((1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321 : Rat) / 2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001)
def q11EdgeS003G024082E0LogP5 : Rat := ((12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849 : Rat) / 508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001)
def q11EdgeS003G024082E0LogP6 : Rat := ((83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881 : Rat) / 111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001)
theorem q11EdgeS003G024082E0LogH6_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 6 0 = q11EdgeS003G024082E0LogH6 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082E0LogH5_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 5 1 = q11EdgeS003G024082E0LogH5 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6614194362271446627769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 219424900328674428483001 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH6)) = q11EdgeS003G024082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 5 0 q11EdgeS003G024082E0LogH6 q11EdgeS003G024082E0LogH5 q11EdgeS003G024082E0LogH6_exact hBridge32
theorem q11EdgeS003G024082E0LogH4_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 4 2 = q11EdgeS003G024082E0LogH4 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH4 = N3.frac (2473201652875861732962932) (21723065132538768419817099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2413673903615418713313011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6614194362271446627769 : Int) * (1 : Int) * (2413673903615418713313011 : Int) = (6614194362271446627769 : Int) * 219424900328674428483001 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH5) = N3.frac (6614194362271446627769) (2413673903615418713313011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2413673903615418713313011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (21723065132538768419817099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2413673903615418713313011 + (6614194362271446627769 : Int) * 9) * (21723065132538768419817099 : Int) = (2473201652875861732962932 : Int) * 9 * 2413673903615418713313011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH5)) = N3.frac (2473201652875861732962932) (21723065132538768419817099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (21723065132538768419817099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21723065132538768419817099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2473201652875861732962932 : Int) * 21723065132538768419817099 = (2473201652875861732962932 : Int) * 21723065132538768419817099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH5)) = q11EdgeS003G024082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 4 1 q11EdgeS003G024082E0LogH5 q11EdgeS003G024082E0LogH4 q11EdgeS003G024082E0LogH5_exact hBridge32
theorem q11EdgeS003G024082E0LogH3_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 3 3 = q11EdgeS003G024082E0LogH3 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH3 = N3.frac (4881089056545105660037356954497381153945002645055) (33366069810784354167843977326580145947891154438693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E0LogH4 = N3.frac (2473201652875861732962932) (21723065132538768419817099) := rfl
  have hInt19 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21723065132538768419817099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4766581401540622023977711046654306563984450634099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6614194362271446627769 : Int) * (2473201652875861732962932 : Int) * (4766581401540622023977711046654306563984450634099 : Int) = (16358236429211948008520843977582084280078858708 : Int) * 219424900328674428483001 * 21723065132538768419817099 := rfl
  have hBridge23 : ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH4) = N3.frac (16358236429211948008520843977582084280078858708) (4766581401540622023977711046654306563984450634099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4766581401540622023977711046654306563984450634099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33366069810784354167843977326580145947891154438693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 4766581401540622023977711046654306563984450634099 + (16358236429211948008520843977582084280078858708 : Int) * 7) * (33366069810784354167843977326580145947891154438693 : Int) = (4881089056545105660037356954497381153945002645055 : Int) * 7 * 4766581401540622023977711046654306563984450634099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH4)) = N3.frac (4881089056545105660037356954497381153945002645055) (33366069810784354167843977326580145947891154438693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33366069810784354167843977326580145947891154438693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33366069810784354167843977326580145947891154438693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4881089056545105660037356954497381153945002645055 : Int) * 33366069810784354167843977326580145947891154438693 = (4881089056545105660037356954497381153945002645055 : Int) * 33366069810784354167843977326580145947891154438693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH4)) = q11EdgeS003G024082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 3 2 q11EdgeS003G024082E0LogH4 q11EdgeS003G024082E0LogH3 q11EdgeS003G024082E0LogH4_exact hBridge32
theorem q11EdgeS003G024082E0LogH2_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 2 4 = q11EdgeS003G024082E0LogH2 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH2 = N3.frac (7482768901188677221724972431466689977403179955117838185068458152714819168) (36606732712954748803136044313156524775414646659449738600372291638235788465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E0LogH3 = N3.frac (4881089056545105660037356954497381153945002645055) (33366069810784354167843977326580145947891154438693) := rfl
  have hInt19 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33366069810784354167843977326580145947891154438693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7321346542590949760627208862631304955082929331889947720074458327647157693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6614194362271446627769 : Int) * (4881089056545105660037356954497381153945002645055 : Int) * (7321346542590949760627208862631304955082929331889947720074458327647157693 : Int) = (32284471719545492219552713767077004464050124645578092998799965013532295 : Int) * 219424900328674428483001 * 33366069810784354167843977326580145947891154438693 := rfl
  have hBridge23 : ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH3) = N3.frac (32284471719545492219552713767077004464050124645578092998799965013532295) (7321346542590949760627208862631304955082929331889947720074458327647157693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7321346542590949760627208862631304955082929331889947720074458327647157693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (36606732712954748803136044313156524775414646659449738600372291638235788465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7321346542590949760627208862631304955082929331889947720074458327647157693 + (32284471719545492219552713767077004464050124645578092998799965013532295 : Int) * 5) * (36606732712954748803136044313156524775414646659449738600372291638235788465 : Int) = (7482768901188677221724972431466689977403179955117838185068458152714819168 : Int) * 5 * 7321346542590949760627208862631304955082929331889947720074458327647157693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH3)) = N3.frac (7482768901188677221724972431466689977403179955117838185068458152714819168) (36606732712954748803136044313156524775414646659449738600372291638235788465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (36606732712954748803136044313156524775414646659449738600372291638235788465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (36606732712954748803136044313156524775414646659449738600372291638235788465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7482768901188677221724972431466689977403179955117838185068458152714819168 : Int) * 36606732712954748803136044313156524775414646659449738600372291638235788465 = (7482768901188677221724972431466689977403179955117838185068458152714819168 : Int) * 36606732712954748803136044313156524775414646659449738600372291638235788465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH3)) = q11EdgeS003G024082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 2 3 q11EdgeS003G024082E0LogH3 q11EdgeS003G024082E0LogH2 q11EdgeS003G024082E0LogH3_exact hBridge32
theorem q11EdgeS003G024082E0LogH1_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 1 5 = q11EdgeS003G024082E0LogH1 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH1 = N3.frac (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347) (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E0LogH2 = N3.frac (7482768901188677221724972431466689977403179955117838185068458152714819168) (36606732712954748803136044313156524775414646659449738600372291638235788465) := rfl
  have hInt19 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (36606732712954748803136044313156524775414646659449738600372291638235788465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6614194362271446627769 : Int) * (7482768901188677221724972431466689977403179955117838185068458152714819168 : Int) * (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) = (49492487880422256362773548578255479911038145717030502379821902446073544228797863691506242276192 : Int) * 219424900328674428483001 * 36606732712954748803136044313156524775414646659449738600372291638235788465 := rfl
  have hBridge23 : ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH2) = N3.frac (49492487880422256362773548578255479911038145717030502379821902446073544228797863691506242276192) (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 + (49492487880422256362773548578255479911038145717030502379821902446073544228797863691506242276192 : Int) * 3) * (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) = (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347 : Int) * 3 * 8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH2)) = N3.frac (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347) (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347 : Int) * 8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 = (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347 : Int) * 8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH2)) = q11EdgeS003G024082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 1 4 q11EdgeS003G024082E0LogH2 q11EdgeS003G024082E0LogH1 q11EdgeS003G024082E0LogH2_exact hBridge32
theorem q11EdgeS003G024082E0LogH0_exact : hsum (q11EdgeS003G024082E0LogY ^ 2) 0 6 = q11EdgeS003G024082E0LogH0 := by
  have hBridge1 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt2 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge6 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge8 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082E0LogH0 = N3.frac (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308) (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082E0LogH1 = N3.frac (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347) (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465) := rfl
  have hInt19 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (6614194362271446627769 : Int) * (2726968713513262727600648538462995390132960644420778843739699714405570476001640009165638603737347 : Int) * (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) = (18036701091010042006435694778509199141352577313741986887376014368000014908067788147476308499970635506571482523352588843 : Int) * 219424900328674428483001 * 8032428676898521413713624969654219730665767496111245024079633435878490795318526436422397084383465 := rfl
  have hBridge23 : ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH1) = N3.frac (18036701091010042006435694778509199141352577313741986887376014368000014908067788147476308499970635506571482523352588843) (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 + (18036701091010042006435694778509199141352577313741986887376014368000014908067788147476308499970635506571482523352588843 : Int) * 1) * (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) = (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308 : Int) * 1 * 1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH1)) = N3.frac (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308) (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308 : Int) * 1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 = (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308 : Int) * 1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082E0LogY ^ 2) * q11EdgeS003G024082E0LogH1)) = q11EdgeS003G024082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 0 5 q11EdgeS003G024082E0LogH1 q11EdgeS003G024082E0LogH0 q11EdgeS003G024082E0LogH1_exact hBridge32
theorem q11EdgeS003G024082E0LogP0_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082E0LogP0 := by
  have hBridge1 : q11EdgeS003G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082E0LogP1_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082E0LogP1 := by
  have hBridge1 : q11EdgeS003G024082E0LogP1 = N3.frac (6614194362271446627769) (219424900328674428483001) := rfl
  have hBridge2 : q11EdgeS003G024082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt4 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge8 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge10 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (6614194362271446627769 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 1 * 219424900328674428483001 := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogP0 * (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6614194362271446627769 : Int) * 219424900328674428483001 = (6614194362271446627769 : Int) * 219424900328674428483001 := rfl
  have hBridge19 : (q11EdgeS003G024082E0LogP0 * (q11EdgeS003G024082E0LogY ^ 2)) = q11EdgeS003G024082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 0 q11EdgeS003G024082E0LogP0 q11EdgeS003G024082E0LogP1 q11EdgeS003G024082E0LogP0_exact hBridge19
theorem q11EdgeS003G024082E0LogP2_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082E0LogP2 := by
  have hBridge1 : q11EdgeS003G024082E0LogP2 = N3.frac (43747567061903388554020948148483162041917361) (48147286884248707312906172188427339030145966001) := rfl
  have hBridge2 : q11EdgeS003G024082E0LogP1 = N3.frac (6614194362271446627769) (219424900328674428483001) := rfl
  have hBridge3 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt4 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge8 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge10 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge9.trans hBridge8
  have hInt11 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (48147286884248707312906172188427339030145966001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6614194362271446627769 : Int) * (6614194362271446627769 : Int) * (48147286884248707312906172188427339030145966001 : Int) = (43747567061903388554020948148483162041917361 : Int) * 219424900328674428483001 * 219424900328674428483001 := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogP1 * (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (43747567061903388554020948148483162041917361) (48147286884248707312906172188427339030145966001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (48147286884248707312906172188427339030145966001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (48147286884248707312906172188427339030145966001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43747567061903388554020948148483162041917361 : Int) * 48147286884248707312906172188427339030145966001 = (43747567061903388554020948148483162041917361 : Int) * 48147286884248707312906172188427339030145966001 := rfl
  have hBridge19 : (q11EdgeS003G024082E0LogP1 * (q11EdgeS003G024082E0LogY ^ 2)) = q11EdgeS003G024082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 1 q11EdgeS003G024082E0LogP1 q11EdgeS003G024082E0LogP2 q11EdgeS003G024082E0LogP1_exact hBridge19
theorem q11EdgeS003G024082E0LogP3_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082E0LogP3 := by
  have hBridge1 : q11EdgeS003G024082E0LogP3 = N3.frac (289354911423933427114752541767054768689871975424875133866425797609) (10564713625672366176951239340016313066497733523650718210785654152449001) := rfl
  have hBridge2 : q11EdgeS003G024082E0LogP2 = N3.frac (43747567061903388554020948148483162041917361) (48147286884248707312906172188427339030145966001) := rfl
  have hBridge3 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt4 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge8 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge10 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge9.trans hBridge8
  have hInt11 : (48147286884248707312906172188427339030145966001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (10564713625672366176951239340016313066497733523650718210785654152449001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (43747567061903388554020948148483162041917361 : Int) * (6614194362271446627769 : Int) * (10564713625672366176951239340016313066497733523650718210785654152449001 : Int) = (289354911423933427114752541767054768689871975424875133866425797609 : Int) * 48147286884248707312906172188427339030145966001 * 219424900328674428483001 := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogP2 * (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (289354911423933427114752541767054768689871975424875133866425797609) (10564713625672366176951239340016313066497733523650718210785654152449001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10564713625672366176951239340016313066497733523650718210785654152449001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (10564713625672366176951239340016313066497733523650718210785654152449001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (289354911423933427114752541767054768689871975424875133866425797609 : Int) * 10564713625672366176951239340016313066497733523650718210785654152449001 = (289354911423933427114752541767054768689871975424875133866425797609 : Int) * 10564713625672366176951239340016313066497733523650718210785654152449001 := rfl
  have hBridge19 : (q11EdgeS003G024082E0LogP2 * (q11EdgeS003G024082E0LogY ^ 2)) = q11EdgeS003G024082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 2 q11EdgeS003G024082E0LogP2 q11EdgeS003G024082E0LogP3 q11EdgeS003G024082E0LogP2_exact hBridge19
theorem q11EdgeS003G024082E0LogP4_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082E0LogP4 := by
  have hBridge1 : q11EdgeS003G024082E0LogP4 = N3.frac (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321) (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001) := rfl
  have hBridge2 : q11EdgeS003G024082E0LogP3 = N3.frac (289354911423933427114752541767054768689871975424875133866425797609) (10564713625672366176951239340016313066497733523650718210785654152449001) := rfl
  have hBridge3 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt4 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge8 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge10 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge9.trans hBridge8
  have hInt11 : (10564713625672366176951239340016313066497733523650718210785654152449001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (289354911423933427114752541767054768689871975424875133866425797609 : Int) * (6614194362271446627769 : Int) * (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 : Int) = (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321 : Int) * 10564713625672366176951239340016313066497733523650718210785654152449001 * 219424900328674428483001 := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogP3 * (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321) (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321 : Int) * 2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 = (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321 : Int) * 2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 := rfl
  have hBridge19 : (q11EdgeS003G024082E0LogP3 * (q11EdgeS003G024082E0LogY ^ 2)) = q11EdgeS003G024082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 3 q11EdgeS003G024082E0LogP3 q11EdgeS003G024082E0LogP4 q11EdgeS003G024082E0LogP3_exact hBridge19
theorem q11EdgeS003G024082E0LogP5_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082E0LogP5 := by
  have hBridge1 : q11EdgeS003G024082E0LogP5 = N3.frac (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849) (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001) := rfl
  have hBridge2 : q11EdgeS003G024082E0LogP4 = N3.frac (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321) (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001) := rfl
  have hBridge3 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt4 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge8 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge10 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge9.trans hBridge8
  have hInt11 : (2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1913849623835734280420158611528677893267353687661007738886729567722744609708029153204321 : Int) * (6614194362271446627769 : Int) * (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 : Int) = (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849 : Int) * 2318161234314147594145346311588519402789543288920994234943617153211685655214581944133447932001 * 219424900328674428483001 := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogP4 * (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849) (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849 : Int) * 508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 = (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849 : Int) * 508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 := rfl
  have hBridge19 : (q11EdgeS003G024082E0LogP4 * (q11EdgeS003G024082E0LogY ^ 2)) = q11EdgeS003G024082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 4 q11EdgeS003G024082E0LogP4 q11EdgeS003G024082E0LogP5 q11EdgeS003G024082E0LogP4_exact hBridge19
theorem q11EdgeS003G024082E0LogP6_exact : (q11EdgeS003G024082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082E0LogP6 := by
  have hBridge1 : q11EdgeS003G024082E0LogP6 = N3.frac (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881) (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001) := rfl
  have hBridge2 : q11EdgeS003G024082E0LogP5 = N3.frac (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849) (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001) := rfl
  have hBridge3 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hInt4 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge8 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge10 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge9.trans hBridge8
  have hInt11 : (508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12658573392209642518132319312736733382510533419749788821437161919403489004120139024322120765558655596089389849 : Int) * (6614194362271446627769 : Int) * (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 : Int) = (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881 : Int) * 508662297785178723250233827033945161048218057139481472837178414935278920281735295895142720036013473216611055032415001 * 219424900328674428483001 := rfl
  have hBridge15 : (q11EdgeS003G024082E0LogP5 * (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881) (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881 : Int) * 111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 = (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881 : Int) * 111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 := rfl
  have hBridge19 : (q11EdgeS003G024082E0LogP5 * (q11EdgeS003G024082E0LogY ^ 2)) = q11EdgeS003G024082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0LogY ^ 2) 5 q11EdgeS003G024082E0LogP5 q11EdgeS003G024082E0LogP6 q11EdgeS003G024082E0LogP5_exact hBridge19
def q11EdgeS003G024082E0LogPositive : QI := ⟨((1900672399141 : Rat) / 1099511627776), ((950336199867 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082E0LogPositive_exact : logPos q11EdgeS003G024082E0LogArgument q11EdgeS003G024082E0LogK = q11EdgeS003G024082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082E0LogArgument q11EdgeS003G024082E0LogK q11EdgeS003G024082E0LogDown q11EdgeS003G024082E0LogUp q11EdgeS003G024082E0LogY q11EdgeS003G024082E0LogH0 q11EdgeS003G024082E0LogP6 q11EdgeS003G024082E0LogPositive
    q11EdgeS003G024082E0LogDown_exact q11EdgeS003G024082E0LogUp_exact q11EdgeS003G024082E0LogY_exact q11EdgeS003G024082E0LogH0_exact q11EdgeS003G024082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E0LogDown = N3.frac (193550209557) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G024082E0LogUp = N3.frac (774200838229) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082E0LogY = N3.frac (-81327697387) (468428116501) := rfl
  have hBridge7 : q11EdgeS003G024082E0LogH0 = N3.frac (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308) (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465) := rfl
  have hBridge8 : q11EdgeS003G024082E0LogP6 = N3.frac (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881) (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (193550209557 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193550209556 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (468428116501 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 468428116500 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-81327697387 : Int) * 1 < (0 : Int) * 468428116501 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 81327697386 rfl
  have hBridge16 : q11EdgeS003G024082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082E0LogY) = N3.frac (81327697387) (468428116501) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-81327697387) (468428116501))
  have hInt18 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-81327697387 : Int) * (1780551562916654318068495905451129182173428145302045290268199222118741473684280588424145833424757320202128788210670567308 : Int) * (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) = (-144808158690835553482361481336777997845245359153513405079100682405901803553081595674157227544725573171311791760798429102372639224196 : Int) * 468428116501 * 1762514861825644276062060210672619983032075567988303303380823207750741458776212800276669524924786684695557305687317978465 := rfl
  have hBridge22 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0) = N3.frac (-144808158690835553482361481336777997845245359153513405079100682405901803553081595674157227544725573171311791760798429102372639224196) (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-144808158690835553482361481336777997845245359153513405079100682405901803553081595674157227544725573171311791760798429102372639224196 : Int) * (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) = (-289616317381671106964722962673555995690490718307026810158201364811803607106163191348314455089451146342623583521596858204745278448392 : Int) * 1 * 825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) = N3.frac (-289616317381671106964722962673555995690490718307026810158201364811803607106163191348314455089451146342623583521596858204745278448392) (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52282748869989880455714895352748342869974846458572868667026320417466180653125443992605844587477971244411552197746213817498911332989204382780855451014501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81327697387 : Int) * (83726264765152359325147967645319036242471457517696965733352756663928665873340518763548835924532881176955457288203576756391830116881 : Int) * (52282748869989880455714895352748342869974846458572868667026320417466180653125443992605844587477971244411552197746213817498911332989204382780855451014501 : Int) = (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * 468428116501 * 111613173992467352846703914708120726043708193448138505310191349097115927079557206864473702830375463898058255719259660541276778104005905898001 := rfl
  have hBridge32 : ((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) = N3.frac (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947) (52282748869989880455714895352748342869974846458572868667026320417466180653125443992605844587477971244411552197746213817498911332989204382780855451014501) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (468428116501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-81327697387 : Int) * (-81327697387 : Int) * (219424900328674428483001 : Int) = (6614194362271446627769 : Int) * 468428116501 * 468428116501 := rfl
  have hBridge37 : (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) = N3.frac (6614194362271446627769) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082E0LogY ^ 2) = (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogY) := pow_two q11EdgeS003G024082E0LogY
  have hBridge39 : (q11EdgeS003G024082E0LogY ^ 2) = N3.frac (6614194362271446627769) (219424900328674428483001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 219424900328674428483001 - (6614194362271446627769 : Int) * 1) * (219424900328674428483001 : Int) = (212810705966402981855232 : Int) * 1 * 219424900328674428483001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2)) = N3.frac (212810705966402981855232) (219424900328674428483001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (52282748869989880455714895352748342869974846458572868667026320417466180653125443992605844587477971244411552197746213817498911332989204382780855451014501 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (219424900328674428483001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (50706773389076100507833244614697559466306290439523326906203990620285043327921016330835308770212945000661957628357510558268182975979884173253566877663232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (212810705966402981855232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * 219424900328674428483001 * (50706773389076100507833244614697559466306290439523326906203990620285043327921016330835308770212945000661957628357510558268182975979884173253566877663232 : Int) = (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * 52282748869989880455714895352748342869974846458572868667026320417466180653125443992605844587477971244411552197746213817498911332989204382780855451014501 * (212810705966402981855232 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))) = N3.frac (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947) (50706773389076100507833244614697559466306290439523326906203990620285043327921016330835308770212945000661957628357510558268182975979884173253566877663232) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (50706773389076100507833244614697559466306290439523326906203990620285043327921016330835308770212945000661957628357510558268182975979884173253566877663232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * (25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 : Int) = (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * 1 * 50706773389076100507833244614697559466306290439523326906203990620285043327921016330835308770212945000661957628357510558268182975979884173253566877663232 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2)))) = N3.frac (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947) (25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G024082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G024082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((774200838229 : Int) * 274877906944 - (193550209557 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS003G024082E0LogUp - q11EdgeS003G024082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (774200838228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (193550209557 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (774200838228 : Int) = (1 : Int) * 1099511627776 * (193550209557 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082E0LogUp - q11EdgeS003G024082E0LogDown) / q11EdgeS003G024082E0LogDown) = N3.frac (1) (774200838228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-289616317381671106964722962673555995690490718307026810158201364811803607106163191348314455089451146342623583521596858204745278448392 : Int) * 25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 - (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * 825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965) * (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) = (-10272242168095242804888148331891755513063423169524060372481573965498764431456934803950766549062589163956131480675642975935975756876578238415556055996086609 : Int) * 825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 * 25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) = N3.frac (-10272242168095242804888148331891755513063423169524060372481573965498764431456934803950766549062589163956131480675642975935975756876578238415556055996086609) (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-10272242168095242804888148331891755513063423169524060372481573965498764431456934803950766549062589163956131480675642975935975756876578238415556055996086609 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480) * (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 : Int) = (4827535686646343468817070754679409903540067893108687872751444609566019533614285453963588414001188615192286785583845333786293595231111240745290468085017777070683506135423 : Int) * 29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogK : Rat) * L2.lo)) = N3.frac (4827535686646343468817070754679409903540067893108687872751444609566019533614285453963588414001188615192286785583845333786293595231111240745290468085017777070683506135423) (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-289616317381671106964722962673555995690490718307026810158201364811803607106163191348314455089451146342623583521596858204745278448392 : Int) * 25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 + (6809264324164151702144721451656573526598204253984085026330221526886238196701671780807495134266524529690661828313224135294861777744810808289947 : Int) * 825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965) * (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) = (-10272242152365842216068957899937448959736738323082208545778337554675952704349724569569904735397275403800459817090214152532428004345447531825043088846309039 : Int) * 825611517030006814496582545871030636982649737381460686001395400729548846220754498495567197253744300401144071305620655894634829150965 * 25353386694538050253916622307348779733153145219761663453101995310142521663960508165417654385106472500330978814178755279134091487989942086626783438831616 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) = N3.frac (-10272242152365842216068957899937448959736738323082208545778337554675952704349724569569904735397275403800459817090214152532428004345447531825043088846309039) (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (774200838228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-10272242152365842216068957899937448959736738323082208545778337554675952704349724569569904735397275403800459817090214152532428004345447531825043088846309039 : Int) * 774200838228 + (1 : Int) * 29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480) * (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) = (-10272242152328018488443946419202302711861746361272560239202589689896371709613743483326142881877453085793257547396674808881847388472919252219006372880008879 : Int) * 29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 * 774200838228 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogUp - q11EdgeS003G024082E0LogDown) / q11EdgeS003G024082E0LogDown)) = N3.frac (-10272242152328018488443946419202302711861746361272560239202589689896371709613743483326142881877453085793257547396674808881847388472919252219006372880008879) (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-10272242152328018488443946419202302711861746361272560239202589689896371709613743483326142881877453085793257547396674808881847388472919252219006372880008879 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480) * (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 : Int) = (4827535688150023155986341403405494340465145131625158176768927359866318881082488973248243747019563939341995162060453809878419984734093225192650441050445450346646507826817 : Int) * 29283161632191448043273698764987840591791882728824721288332804583214612521874386931057390814797975737882280530376462347399875668628383110053934871850516480 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogUp - q11EdgeS003G024082E0LogDown) / q11EdgeS003G024082E0LogDown)) + ((q11EdgeS003G024082E0LogK : Rat) * L2.hi)) = N3.frac (4827535688150023155986341403405494340465145131625158176768927359866318881082488973248243747019563939341995162060453809878419984734093225192650441050445450346646507826817) (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1900672399141 : Int) * 2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 ≤ (4827535686646343468817070754679409903540067893108687872751444609566019533614285453963588414001188615192286785583845333786293595231111240745290468085017777070683506135423 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2336849364647225316003053233865214515935002184140970628234074526434929609912755254405349793742668284813797868456966992989401178497983807165000696116310839873825824309248 rfl
  have hInt115 : (4827535686646343468817070754679409903540067893108687872751444609566019533614285453963588414001188615192286785583845333786293595231111240745290468085017777070683506135423 : Int) * 1099511627776 < ((1900672399141 : Int)+1) * 2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 455810550532165404676582649941761858862044737476987563478572395029476644080697478735346809536252436038317813227189648722775685041557733939691273931689160126174175690751 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogK : Rat) * L2.lo))) = N3.frac (1900672399141) 1099511627776 := root129_rdn_cert (1900672399141 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1900672399734 : Int)-1) * 2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 < (4827535688150023155986341403405494340465145131625158176768927359866318881082488973248243747019563939341995162060453809878419984734093225192650441050445450346646507826817 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2395480071639151301175210014447275311854491942537772279030585374341503136911929541266172627379101675859327447328900958930219288808871134232089243350685283529483974868991 rfl
  have hInt119 : (4827535688150023155986341403405494340465145131625158176768927359866318881082488973248243747019563939341995162060453809878419984734093225192650441050445450346646507826817 : Int) * 1099511627776 ≤ (1900672399734 : Int) * 2792659915179390720679635883806976374797046921617958191712646921464406253993452733140696603278920720852115681684156641712176863539541541104691970048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 397179843540239419504425869359701062942554979080185912682061547122903117081523191874523975899819044992788234355255682781957574730670406872602726697314716470516025131008 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogUp - q11EdgeS003G024082E0LogDown) / q11EdgeS003G024082E0LogDown)) + ((q11EdgeS003G024082E0LogK : Rat) * L2.hi))) = N3.frac (1900672399734) 1099511627776 := root129_rup_cert (1900672399734 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082E0LogPositive.lo = N3.frac (1900672399141) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G024082E0LogPositive.hi = N3.frac (950336199867) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1900672399141 : Int) * 1099511627776 = (1900672399141 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogK : Rat) * L2.lo))) = q11EdgeS003G024082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1900672399734 : Int) * 549755813888 = (950336199867 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082E0LogY * q11EdgeS003G024082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082E0LogY) * q11EdgeS003G024082E0LogP6) / ((1 : Rat) - (q11EdgeS003G024082E0LogY ^ 2))))) + ((q11EdgeS003G024082E0LogUp - q11EdgeS003G024082E0LogDown) / q11EdgeS003G024082E0LogDown)) + ((q11EdgeS003G024082E0LogK : Rat) * L2.hi))) = q11EdgeS003G024082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082E0LogValue : QI := ⟨((1900672399141 : Rat) / 1099511627776), ((950336199867 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082E0LogValue_exact : logI q11EdgeS003G024082E0LogArgument = q11EdgeS003G024082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082E0LogArgument q11EdgeS003G024082E0LogK q11EdgeS003G024082E0LogPositive q11EdgeS003G024082E0LogValue q11EdgeS003G024082E0LogK_exact q11EdgeS003G024082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E0LogArgument = N3.frac (147362695447574735782207118159582344414687601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (147362695447574735782207118159582344414687601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147362695447574735782207118159582344414687600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082E0LogPositive.lo = N3.frac (1900672399141) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G024082E0LogPositive.hi = N3.frac (950336199867) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G024082E0LogValue.lo = N3.frac (1900672399141) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G024082E0LogValue.hi = N3.frac (950336199867) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1900672399141 : Int) * 1099511627776 = (1900672399141 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G024082E0LogPositive.lo = q11EdgeS003G024082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (950336199867 : Int) * 549755813888 = (950336199867 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G024082E0LogPositive.hi = q11EdgeS003G024082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082E0AtanMagnitude : Rat := ((12014769027977344123801 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082E0AtanReduced : Rat := ((1734364624850000000000 : Rat) / 12014769027977344123801)
def q11EdgeS003G024082E0AtanRatio : Rat := ((-5077310528577344123801 : Rat) / 49793440736759376495204)
def q11EdgeS003G024082E0AtanDown : Rat := ((-112114404657 : Rat) / 1099511627776)
def q11EdgeS003G024082E0AtanUp : Rat := ((-7007150291 : Rat) / 68719476736)
def q11EdgeS003G024082E0AtanIndex : Nat := 1
theorem q11EdgeS003G024082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082E0AtanArgument = q11EdgeS003G024082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082E0AtanArgument = N3.frac (12014769027977344123801) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (12014769027977344123801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12014769027977344123801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082E0AtanMagnitude = N3.frac (12014769027977344123801) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12014769027977344123801 : Int) * 1734364624850000000000 = (12014769027977344123801 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082E0AtanArgument = q11EdgeS003G024082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082E0AtanMagnitude = q11EdgeS003G024082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G024082E0AtanMagnitude = N3.frac (12014769027977344123801) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (12014769027977344123801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10280404403127344123800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (12014769027977344123801 : Int) = (1734364624850000000000 : Int) * 1 * (12014769027977344123801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082E0AtanMagnitude) = N3.frac (1734364624850000000000) (12014769027977344123801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082E0AtanReduced = N3.frac (1734364624850000000000) (12014769027977344123801) := rfl
  have hInt14 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 12014769027977344123801 = (1734364624850000000000 : Int) * 12014769027977344123801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082E0AtanMagnitude) = q11EdgeS003G024082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082E0AtanIndex_exact : atIdx q11EdgeS003G024082E0AtanReduced = q11EdgeS003G024082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G024082E0AtanReduced = N3.frac (1734364624850000000000) (12014769027977344123801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (12014769027977344123801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12014769027977344123800 rfl
  have hInt12 : (1 : Int) * 12014769027977344123801 ≤ (1734364624850000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1860147970822655876199 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G024082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (12014769027977344123801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12014769027977344123800 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (1734364624850000000000 : Int) * 8 < (3 : Int) * 12014769027977344123801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22169390085132032371402 rfl
  have hBridge25 : q11EdgeS003G024082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G024082E0AtanIndex]
theorem q11EdgeS003G024082E0AtanRatio_exact : (q11EdgeS003G024082E0AtanReduced - (q11EdgeS003G024082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082E0AtanReduced * ((q11EdgeS003G024082E0AtanIndex : Rat) / 4)) = q11EdgeS003G024082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G024082E0AtanReduced = N3.frac (1734364624850000000000) (12014769027977344123801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G024082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G024082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G024082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (48059076111909376495204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 4 - (1 : Int) * 12014769027977344123801) * (48059076111909376495204 : Int) = (-5077310528577344123801 : Int) * 12014769027977344123801 * 4 := rfl
  have hBridge16 : (q11EdgeS003G024082E0AtanReduced - ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5077310528577344123801) (48059076111909376495204) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (1 : Int) * (12014769027977344123801 : Int) = (433591156212500000000 : Int) * 12014769027977344123801 * 4 := rfl
  have hBridge22 : (q11EdgeS003G024082E0AtanReduced * ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (433591156212500000000) (12014769027977344123801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 12014769027977344123801 + (433591156212500000000 : Int) * 1) * (12014769027977344123801 : Int) = (12448360184189844123801 : Int) * 1 * 12014769027977344123801 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082E0AtanReduced * ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (12448360184189844123801) (12014769027977344123801) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (48059076111909376495204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (12014769027977344123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (49793440736759376495204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12448360184189844123801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5077310528577344123801 : Int) * 12014769027977344123801 * (49793440736759376495204 : Int) = (-5077310528577344123801 : Int) * 48059076111909376495204 * (12448360184189844123801 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082E0AtanReduced - ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082E0AtanReduced * ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5077310528577344123801) (49793440736759376495204) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082E0AtanRatio = N3.frac (-5077310528577344123801) (49793440736759376495204) := rfl
  have hInt35 : (49793440736759376495204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (49793440736759376495204 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5077310528577344123801 : Int) * 49793440736759376495204 = (-5077310528577344123801 : Int) * 49793440736759376495204 := rfl
  have hBridge38 : ((q11EdgeS003G024082E0AtanReduced - ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082E0AtanReduced * ((q11EdgeS003G024082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082E0AtanDown_exact : rdn q11EdgeS003G024082E0AtanRatio = q11EdgeS003G024082E0AtanDown := by
  have hBridge1 : q11EdgeS003G024082E0AtanRatio = N3.frac (-5077310528577344123801) (49793440736759376495204) := rfl
  have hInt2 : 0 < (49793440736759376495204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-112114404657 : Int) * 49793440736759376495204 ≤ (-5077310528577344123801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25090348146969701468452 rfl
  have hInt4 : (-5077310528577344123801 : Int) * 1099511627776 < ((-112114404657 : Int)+1) * 49793440736759376495204 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24703092589789675026751 rfl
  have hBridge5 : (rdn q11EdgeS003G024082E0AtanRatio) = N3.frac (-112114404657) 1099511627776 := root129_rdn_cert (-112114404657 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112114404657 : Int) * 1099511627776 = (-112114404657 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082E0AtanRatio) = q11EdgeS003G024082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082E0AtanUp_exact : rup q11EdgeS003G024082E0AtanRatio = q11EdgeS003G024082E0AtanUp := by
  have hBridge1 : q11EdgeS003G024082E0AtanRatio = N3.frac (-5077310528577344123801) (49793440736759376495204) := rfl
  have hInt2 : 0 < (49793440736759376495204 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-112114404656 : Int)-1) * 49793440736759376495204 < (-5077310528577344123801 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25090348146969701468451 rfl
  have hInt4 : (-5077310528577344123801 : Int) * 1099511627776 ≤ (-112114404656 : Int) * 49793440736759376495204 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24703092589789675026752 rfl
  have hBridge5 : (rup q11EdgeS003G024082E0AtanRatio) = N3.frac (-112114404656) 1099511627776 := root129_rup_cert (-112114404656 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082E0AtanUp = N3.frac (-7007150291) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-112114404656 : Int) * 68719476736 = (-7007150291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082E0AtanRatio) = q11EdgeS003G024082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082E0AtanH0 : Rat := ((990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437 : Rat) / (385 * 2 ^ 400))
def q11EdgeS003G024082E0AtanH1 : Rat := ((817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS003G024082E0AtanH2 : Rat := ((135044945062304446697073137213797766612497550924178253026077249185278335357 : Rat) / (385 * 2 ^ 240))
def q11EdgeS003G024082E0AtanH3 : Rat := ((15947615795414378202179890024803837180073470585671 : Rat) / (77 * 2 ^ 160))
def q11EdgeS003G024082E0AtanH4 : Rat := ((13185057258176579032179095 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G024082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082E0AtanP1 : Rat := ((12569639731593543287649 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G024082E0AtanP2 : Rat := ((157995842982055002942354757599151183555947201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G024082E0AtanP3 : Rat := ((1985950825373853457089988374371718499955584458607429299207799420449 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G024082E0AtanP4 : Rat := ((24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G024082E0AtanP5 : Rat := ((313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G024082E0AtanP6 : Rat := ((3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G024082E0AtanH6_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 6 0 = q11EdgeS003G024082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082E0AtanH5_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 5 1 = q11EdgeS003G024082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12569639731593543287649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH6)) = q11EdgeS003G024082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E0AtanDown ^ 2) 5 0 q11EdgeS003G024082E0AtanH6 q11EdgeS003G024082E0AtanH5 q11EdgeS003G024082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c9716094cfc45a4a : q11EdgeS003G024082E0AtanH4 = N3.frac (13185057258176579032179095) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanH4_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 4 2 = q11EdgeS003G024082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH4 = N3.frac (13185057258176579032179095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9716094cfc45a4a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12569639731593543287649 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12569639731593543287649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH5) = N3.frac (-12569639731593543287649) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12569639731593543287649 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13185057258176579032179095 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH5)) = N3.frac (13185057258176579032179095) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13185057258176579032179095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13185057258176579032179095 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH5)) = q11EdgeS003G024082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E0AtanDown ^ 2) 4 1 q11EdgeS003G024082E0AtanH5 q11EdgeS003G024082E0AtanH4 q11EdgeS003G024082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5cd4e29c7a12bf49 : q11EdgeS003G024082E0AtanH3 = N3.frac (15947615795414378202179890024803837180073470585671) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanH3_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 3 3 = q11EdgeS003G024082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH3 = N3.frac (15947615795414378202179890024803837180073470585671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5cd4e29c7a12bf49
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E0AtanH4 = N3.frac (13185057258176579032179095) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c9716094cfc45a4a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12569639731593543287649 : Int) * (13185057258176579032179095 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18414602175079128294377590725039433734541055295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH4) = N3.frac (-18414602175079128294377590725039433734541055295) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18414602175079128294377590725039433734541055295 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15947615795414378202179890024803837180073470585671 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH4)) = N3.frac (15947615795414378202179890024803837180073470585671) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15947615795414378202179890024803837180073470585671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15947615795414378202179890024803837180073470585671 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH4)) = q11EdgeS003G024082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E0AtanDown ^ 2) 3 2 q11EdgeS003G024082E0AtanH4 q11EdgeS003G024082E0AtanH3 q11EdgeS003G024082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_141712958a83d224 : q11EdgeS003G024082E0AtanH2 = N3.frac (135044945062304446697073137213797766612497550924178253026077249185278335357) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanH2_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 2 4 = q11EdgeS003G024082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH2 = N3.frac (135044945062304446697073137213797766612497550924178253026077249185278335357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_141712958a83d224
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E0AtanH3 = N3.frac (15947615795414378202179890024803837180073470585671) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_5cd4e29c7a12bf49
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12569639731593543287649 : Int) * (15947615795414378202179890024803837180073470585671 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-200455785126229336168154068681391821243741827048881349857285662850677479 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH3) = N3.frac (-200455785126229336168154068681391821243741827048881349857285662850677479) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-200455785126229336168154068681391821243741827048881349857285662850677479 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135044945062304446697073137213797766612497550924178253026077249185278335357 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH3)) = N3.frac (135044945062304446697073137213797766612497550924178253026077249185278335357) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135044945062304446697073137213797766612497550924178253026077249185278335357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135044945062304446697073137213797766612497550924178253026077249185278335357 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH3)) = q11EdgeS003G024082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E0AtanDown ^ 2) 2 3 q11EdgeS003G024082E0AtanH3 q11EdgeS003G024082E0AtanH2 q11EdgeS003G024082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_daf6f326d5d418a0 : q11EdgeS003G024082E0AtanH1 = N3.frac (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanH1_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 1 5 = q11EdgeS003G024082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH1 = N3.frac (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daf6f326d5d418a0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E0AtanH2 = N3.frac (135044945062304446697073137213797766612497550924178253026077249185278335357) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_141712958a83d224
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12569639731593543287649 : Int) * (135044945062304446697073137213797766612497550924178253026077249185278335357 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1697466307006009264294160997368099717659194511436942139949249129059269217808161578865927738105693 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH2) = N3.frac (-1697466307006009264294160997368099717659194511436942139949249129059269217808161578865927738105693) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1697466307006009264294160997368099717659194511436942139949249129059269217808161578865927738105693 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH2)) = N3.frac (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH2)) = q11EdgeS003G024082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E0AtanDown ^ 2) 1 4 q11EdgeS003G024082E0AtanH2 q11EdgeS003G024082E0AtanH1 q11EdgeS003G024082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d6ffb57df028f5df : q11EdgeS003G024082E0AtanH0 = N3.frac (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanH0_exact : hsum (-q11EdgeS003G024082E0AtanDown ^ 2) 0 6 = q11EdgeS003G024082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge8 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (-12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082E0AtanH0 = N3.frac (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6ffb57df028f5df
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082E0AtanH1 = N3.frac (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_daf6f326d5d418a0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12569639731593543287649 : Int) * (817262609908532353929200873883173264969063657573000490009763271624376786772122127022242620256264681 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3424232190884041096068383253989825891126691838976068479234077487990731413157708107211484527382670201108490797549687408323 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH1) = N3.frac (-3424232190884041096068383253989825891126691838976068479234077487990731413157708107211484527382670201108490797549687408323) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3424232190884041096068383253989825891126691838976068479234077487990731413157708107211484527382670201108490797549687408323 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH1)) = N3.frac (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082E0AtanDown ^ 2)) * q11EdgeS003G024082E0AtanH1)) = q11EdgeS003G024082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082E0AtanDown ^ 2) 0 5 q11EdgeS003G024082E0AtanH1 q11EdgeS003G024082E0AtanH0 q11EdgeS003G024082E0AtanH1_exact hBridge33
theorem q11EdgeS003G024082E0AtanP0_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d9cffcb90c3b7137 : q11EdgeS003G024082E0AtanP1 = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanP1_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP1 = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9cffcb90c3b7137
  have hBridge2 : q11EdgeS003G024082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge10 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12569639731593543287649 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0AtanP0 * (q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12569639731593543287649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12569639731593543287649 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E0AtanP0 * (q11EdgeS003G024082E0AtanDown ^ 2)) = q11EdgeS003G024082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0AtanDown ^ 2) 0 q11EdgeS003G024082E0AtanP0 q11EdgeS003G024082E0AtanP1 q11EdgeS003G024082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_56a1942b9ae1126a : q11EdgeS003G024082E0AtanP2 = N3.frac (157995842982055002942354757599151183555947201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanP2_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP2 = N3.frac (157995842982055002942354757599151183555947201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56a1942b9ae1126a
  have hBridge2 : q11EdgeS003G024082E0AtanP1 = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d9cffcb90c3b7137
  have hBridge3 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge10 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12569639731593543287649 : Int) * (12569639731593543287649 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (157995842982055002942354757599151183555947201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0AtanP1 * (q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (157995842982055002942354757599151183555947201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (157995842982055002942354757599151183555947201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (157995842982055002942354757599151183555947201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E0AtanP1 * (q11EdgeS003G024082E0AtanDown ^ 2)) = q11EdgeS003G024082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0AtanDown ^ 2) 1 q11EdgeS003G024082E0AtanP1 q11EdgeS003G024082E0AtanP2 q11EdgeS003G024082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f30faf13c1f291d1 : q11EdgeS003G024082E0AtanP3 = N3.frac (1985950825373853457089988374371718499955584458607429299207799420449) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanP3_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP3 = N3.frac (1985950825373853457089988374371718499955584458607429299207799420449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f30faf13c1f291d1
  have hBridge2 : q11EdgeS003G024082E0AtanP2 = N3.frac (157995842982055002942354757599151183555947201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_56a1942b9ae1126a
  have hBridge3 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge10 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (157995842982055002942354757599151183555947201 : Int) * (12569639731593543287649 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1985950825373853457089988374371718499955584458607429299207799420449 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0AtanP2 * (q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (1985950825373853457089988374371718499955584458607429299207799420449) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1985950825373853457089988374371718499955584458607429299207799420449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1985950825373853457089988374371718499955584458607429299207799420449 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E0AtanP2 * (q11EdgeS003G024082E0AtanDown ^ 2)) = q11EdgeS003G024082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0AtanDown ^ 2) 2 q11EdgeS003G024082E0AtanP2 q11EdgeS003G024082E0AtanP3 q11EdgeS003G024082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_eaf66fe7333313c7 : q11EdgeS003G024082E0AtanP4 = N3.frac (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanP4_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP4 = N3.frac (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eaf66fe7333313c7
  have hBridge2 : q11EdgeS003G024082E0AtanP3 = N3.frac (1985950825373853457089988374371718499955584458607429299207799420449) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f30faf13c1f291d1
  have hBridge3 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge10 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1985950825373853457089988374371718499955584458607429299207799420449 : Int) * (12569639731593543287649 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0AtanP3 * (q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E0AtanP3 * (q11EdgeS003G024082E0AtanDown ^ 2)) = q11EdgeS003G024082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0AtanDown ^ 2) 3 q11EdgeS003G024082E0AtanP3 q11EdgeS003G024082E0AtanP4 q11EdgeS003G024082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0b66696502e209f8 : q11EdgeS003G024082E0AtanP5 = N3.frac (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanP5_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP5 = N3.frac (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b66696502e209f8
  have hBridge2 : q11EdgeS003G024082E0AtanP4 = N3.frac (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_eaf66fe7333313c7
  have hBridge3 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge10 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24962686399610179124811663583275991067957214959507660511134985762862649638454856299734401 : Int) * (12569639731593543287649 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0AtanP4 * (q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E0AtanP4 * (q11EdgeS003G024082E0AtanDown ^ 2)) = q11EdgeS003G024082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0AtanDown ^ 2) 4 q11EdgeS003G024082E0AtanP4 q11EdgeS003G024082E0AtanP5 q11EdgeS003G024082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_47f4075868217383 : q11EdgeS003G024082E0AtanP6 = N3.frac (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanP6_exact : (q11EdgeS003G024082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G024082E0AtanP6 = N3.frac (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47f4075868217383
  have hBridge2 : q11EdgeS003G024082E0AtanP5 = N3.frac (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0b66696502e209f8
  have hBridge3 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-112114404657 : Int) * (-112114404657 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12569639731593543287649 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082E0AtanDown ^ 2) = (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanDown) := pow_two q11EdgeS003G024082E0AtanDown
  have hBridge10 : (q11EdgeS003G024082E0AtanDown ^ 2) = N3.frac (12569639731593543287649) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (313771974775849885393435099178298228777354729795339129705158066179177336413569252551072888181700346335043713249 : Int) * (12569639731593543287649 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082E0AtanP5 * (q11EdgeS003G024082E0AtanDown ^ 2)) = N3.frac (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082E0AtanP5 * (q11EdgeS003G024082E0AtanDown ^ 2)) = q11EdgeS003G024082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082E0AtanDown ^ 2) 5 q11EdgeS003G024082E0AtanP5 q11EdgeS003G024082E0AtanP6 q11EdgeS003G024082E0AtanP5_exact hBridge19
def q11EdgeS003G024082E0AtanSeries : QI := ⟨((-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337 : Rat) / (5005 * 2 ^ 520)), ((-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS003G024082E0AtanShifted : QI := ⟨((234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711 : Rat) / (477313995361328125 * 2 ^ 520)), ((234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G024082E0AtanPositive : QI := ⟨((2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903 : Rat) / (477313995361328125 * 2 ^ 520)), ((2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS003G024082E0AtanValue : QI := ⟨((1569480183645 : Rat) / 1099511627776), ((1569480183647 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f2d138a61467f8c1 : q11EdgeS003G024082E0AtanSeries.lo = N3.frac (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9e898add21e8357 : q11EdgeS003G024082E0AtanSeries.hi = N3.frac (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanSeries_exact : atser q11EdgeS003G024082E0AtanRatio = q11EdgeS003G024082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082E0AtanRatio q11EdgeS003G024082E0AtanDown q11EdgeS003G024082E0AtanUp q11EdgeS003G024082E0AtanH0 q11EdgeS003G024082E0AtanP6 q11EdgeS003G024082E0AtanSeries
    q11EdgeS003G024082E0AtanDown_exact q11EdgeS003G024082E0AtanUp_exact q11EdgeS003G024082E0AtanH0_exact q11EdgeS003G024082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E0AtanDown = N3.frac (-112114404657) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082E0AtanUp = N3.frac (-7007150291) (68719476736) := rfl
  have hBridge6 : q11EdgeS003G024082E0AtanH0 = N3.frac (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d6ffb57df028f5df
  have hBridge7 : q11EdgeS003G024082E0AtanP6 = N3.frac (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_47f4075868217383
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-112114404657 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 112114404656 rfl
  have hBridge11 : q11EdgeS003G024082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-112114404657 : Int) * (990741970872575765921460497967169745725810038400274983960569774780158603063326151825201976485470394901714230411958097541437 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-111076446233081666804410332749531994773311262814321138491829504261986054838481587982101313522448226535004378971381605959488544643272109 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanH0) = N3.frac (-111076446233081666804410332749531994773311262814321138491829504261986054838481587982101313522448226535004378971381605959488544643272109) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G024082E0AtanDown) = N3.frac (112114404657) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-112114404657) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (112114404657 : Int) * (3944000680803089788213695430025982202014563073857768891325142788243008767311953156547039658859324402763021876919065269640940279361601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) = N3.frac (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) / (13 : Rat)) = N3.frac (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-111076446233081666804410332749531994773311262814321138491829504261986054838481587982101313522448226535004378971381605959488544643272109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanH0) - (((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) / (13 : Rat))) = N3.frac (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-111076446233081666804410332749531994773311262814321138491829504261986054838481587982101313522448226535004378971381605959488544643272109 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (442179288295041100251694678631284596620540645069539679545213315519381946989611070346143273168781531129008283585047732078719195574317160141375857 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1745681389428540825342236694372377529631460955706497266938377158115890994968740588356169820286705000638945026768885134527153841769152939020428576574244351282447 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanH0) + (((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) / (13 : Rat))) = N3.frac (-1745681389428540825342236694372377529631460955706497266938377158115890994968740588356169820286705000638945026768885134527153841769152939020428576574244351282447) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-7007150291 : Int) * 1099511627776 - (-112114404657 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G024082E0AtanUp - q11EdgeS003G024082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1745681389428540825342236694372377529631460955706497266938377158115890994968740588356169820286705000638945026768885134527153841769152939020428576574244351282447 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanH0) + (((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G024082E0AtanUp - q11EdgeS003G024082E0AtanDown)) = N3.frac (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G024082E0AtanSeries.lo = N3.frac (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d138a61467f8c1
  have hBridge53 : q11EdgeS003G024082E0AtanSeries.hi = N3.frac (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9e898add21e8357
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanH0) - (((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) / (13 : Rat))) = q11EdgeS003G024082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G024082E0AtanDown * q11EdgeS003G024082E0AtanH0) + (((-q11EdgeS003G024082E0AtanDown) * q11EdgeS003G024082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G024082E0AtanUp - q11EdgeS003G024082E0AtanDown)) = q11EdgeS003G024082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_8e5379bae0a79d92 : q11EdgeS003G024082E0AtanShifted.lo = N3.frac (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3e7d6f8ffe13e88a : q11EdgeS003G024082E0AtanShifted.hi = N3.frac (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanShifted_exact : atanS q11EdgeS003G024082E0AtanReduced = q11EdgeS003G024082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082E0AtanReduced q11EdgeS003G024082E0AtanRatio q11EdgeS003G024082E0AtanIndex q11EdgeS003G024082E0AtanSeries q11EdgeS003G024082E0AtanShifted
    q11EdgeS003G024082E0AtanIndex_exact q11EdgeS003G024082E0AtanRatio_exact q11EdgeS003G024082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G024082E0AtanSeries.lo = N3.frac (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f2d138a61467f8c1
  have hBridge9 : q11EdgeS003G024082E0AtanSeries.hi = N3.frac (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b9e898add21e8357
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((244978663126864154172 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1745681389428881303394223876019571334534007044845895083235080703669140809221690512455351820810871530959284988547854470905514328522853552801020800787553210692337 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G024082E0AtanSeries.lo) = N3.frac (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((244978663126864154174 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1745681389412916473847905153254312635496346158346225533234338977505840914385815602803376893358002868593112249453230200736891201621561221902153738706286368951567 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G024082E0AtanSeries.hi) = N3.frac (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G024082E0AtanShifted.lo = N3.frac (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5379bae0a79d92
  have hBridge21 : q11EdgeS003G024082E0AtanShifted.hi = N3.frac (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e7d6f8ffe13e88a
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G024082E0AtanSeries.lo) = q11EdgeS003G024082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G024082E0AtanSeries.hi) = q11EdgeS003G024082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G024082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_f15570409b3c9fca : q11EdgeS003G024082E0AtanPositive.lo = N3.frac (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00ce4c8696123ab4 : q11EdgeS003G024082E0AtanPositive.hi = N3.frac (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G024082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082E0AtanPositive_exact : atanP q11EdgeS003G024082E0AtanMagnitude = q11EdgeS003G024082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082E0AtanMagnitude q11EdgeS003G024082E0AtanReduced q11EdgeS003G024082E0AtanShifted q11EdgeS003G024082E0AtanPositive
    q11EdgeS003G024082E0AtanReduced_exact q11EdgeS003G024082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E0AtanMagnitude = N3.frac (12014769027977344123801) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (12014769027977344123801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10280404403127344123800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082E0AtanShifted.lo = N3.frac (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8e5379bae0a79d92
  have hBridge24 : q11EdgeS003G024082E0AtanShifted.hi = N3.frac (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3e7d6f8ffe13e88a
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (234875232363574637046365354243461614212696586700270765233634803329054233872791549786534440059174708230840668391151451860387536447685159158399685803396096792391820894967330337 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082E0AtanShifted.hi) = N3.frac (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (234875232362052112252675909219523206251695638748088765735918352653040560242087223226971893225585733191640252770716228260354301380336040678352187326299021945833065686799583711 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082E0AtanShifted.lo) = N3.frac (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082E0AtanPositive.lo = N3.frac (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f15570409b3c9fca
  have hBridge46 : q11EdgeS003G024082E0AtanPositive.hi = N3.frac (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ce4c8696123ab4
  have hInt47 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082E0AtanShifted.hi) = q11EdgeS003G024082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082E0AtanShifted.lo) = q11EdgeS003G024082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082E0AtanValue_exact : atanI q11EdgeS003G024082E0AtanArgument = q11EdgeS003G024082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082E0AtanArgument q11EdgeS003G024082E0AtanMagnitude q11EdgeS003G024082E0AtanPositive q11EdgeS003G024082E0AtanValue
    q11EdgeS003G024082E0AtanMagnitude_exact q11EdgeS003G024082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E0AtanArgument = N3.frac (12014769027977344123801) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (12014769027977344123801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12014769027977344123801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082E0AtanPositive.lo = N3.frac (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f15570409b3c9fca
  have hBridge10 : q11EdgeS003G024082E0AtanPositive.hi = N3.frac (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_00ce4c8696123ab4
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (1569480183645 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) ≤ (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1472396887541837221814449194242928147237315953773495254798754706770473314354158018139609716133691592941257655100694101008012081712342296081879455410559159830328577462766665728 rfl
  have hInt13 : (2338610654132036132950631159963804881001684837069943296753896566301236561036619744947755109685257219712123423386387780851860154158951740331278511083116674779106503519715559903 : Int) * 1099511627776 < ((1569480183645 : Int)+1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 165935111710181784127152249019285228447113390271058672337632622961641650746381596579466965075423437712761130305149714532101155188873343141311472647923528169671422537233334271 rfl
  have hBridge14 : (rdn q11EdgeS003G024082E0AtanPositive.lo) = N3.frac (1569480183645) 1099511627776 := root129_rdn_cert (1569480183645 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1569480183647 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1508098611535443903448909132933522273122906369926704036179814369035392994493002927408500288781978404187698035748065005156481926123497633851673935037393890179257458715938258943 rfl
  have hInt17 : (2338610654133558657752512264984003383992393792238436363130035163697473004303006008155978231344348892824919222412868579605163483153330077889026575744719827821781213368175719969 : Int) * 1099511627776 ≤ (1569480183647 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 130233387716575102492692310328691102561522974117849890956572960696721970607536687310576392427136626466320749657778810383631310777718005371516993021088797820742541284061741056 rfl
  have hBridge18 : (rup q11EdgeS003G024082E0AtanPositive.hi) = N3.frac (1569480183647) 1099511627776 := root129_rup_cert (1569480183647 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082E0AtanValue.lo = N3.frac (1569480183645) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082E0AtanValue.hi = N3.frac (1569480183647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1569480183645 : Int) * 1099511627776 = (1569480183645 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082E0AtanPositive.lo) = q11EdgeS003G024082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1569480183647 : Int) * 1099511627776 = (1569480183647 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082E0AtanPositive.hi) = q11EdgeS003G024082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082E0 : EV := ⟨⟨((90888901197 : Rat) / 549755813888), ((45444450773 : Rat) / 274877906944)⟩, ⟨((1900672399141 : Rat) / 2199023255552), ((950336199867 : Rat) / 1099511627776)⟩, ⟨((1569480183645 : Rat) / 1099511627776), ((1569480183647 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082E0AtU_exact : edge q11EdgeS003G024082E0U q11EdgeS003G024082Y = q11EdgeS003G024082E0 := by
  refine q11Edge082_exact q11EdgeS003G024082E0U q11EdgeS003G024082Y q11EdgeS003G024082E0LogArgument q11EdgeS003G024082E0AtanArgument q11EdgeS003G024082E0LogValue q11EdgeS003G024082E0AtanValue q11EdgeS003G024082E0
    q11EdgeS003G024082E0LogArgument_exact q11EdgeS003G024082E0AtanArgument_exact q11EdgeS003G024082E0LogValue_exact q11EdgeS003G024082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082E0U = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge5 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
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
  have hInt17 : 0 < (5114720186568947245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5114720186568947244999 rfl
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (12014769027977344123801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12014769027977344123801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082E0LogValue.lo = N3.frac (1900672399141) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G024082E0LogValue.hi = N3.frac (950336199867) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1900672399141 : Int) * (2199023255552 : Int) = (1900672399141 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) = N3.frac (1900672399141) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (950336199867 : Int) * (1099511627776 : Int) = (950336199867 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) = N3.frac (950336199867) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082E0AtanValue.lo = N3.frac (1569480183645) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082E0AtanValue.hi = N3.frac (1569480183647) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1900672399141 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-298350856411 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) - (1 : Rat)) = N3.frac (-298350856411) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12014769027977344123801 : Int) * (-298350856411 : Int) * (11247388635906379195609241354240000 : Int) = (-3584616629077398638441286758538211 : Int) * 5114720186568947245000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3584616629077398638441286758538211) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1569480183645 : Int) * (8787022371801858746569719808 : Int) = (4253204546745264891528515625 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.lo) = N3.frac (4253204546745264891528515625) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11247388635906379195609241354240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3584616629077398638441286758538211 : Int) * 8787022371801858746569719808 + (4253204546745264891528515625 : Int) * 11247388635906379195609241354240000) * (11247388635906379195609241354240000 : Int) = (1859485190756540422715213241461789 : Int) * 11247388635906379195609241354240000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.lo)) = N3.frac (1859485190756540422715213241461789) (11247388635906379195609241354240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((950336199867 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-149175427909 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) - (1 : Rat)) = N3.frac (-149175427909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12014769027977344123801 : Int) * (-149175427909 : Int) * (5623694317953189597804620677120000 : Int) = (-1792308310976320302425360846562109 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1792308310976320302425360846562109) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1569480183647 : Int) * (8787022371801858746569719808 : Int) = (4253204546750684780981171875 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.hi) = N3.frac (4253204546750684780981171875) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1792308310976320302425360846562109 : Int) * 8787022371801858746569719808 + (4253204546750684780981171875 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (929742598944117957402589153437891 : Int) * 5623694317953189597804620677120000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.hi)) = N3.frac (929742598944117957402589153437891) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11247388635906379195609241354240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (181777802394 : Int) * 11247388635906379195609241354240000 ≤ (1859485190756540422715213241461789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7778618594457889467309283044491264 rfl
  have hInt80 : (1859485190756540422715213241461789 : Int) * 1099511627776 < ((181777802394 : Int)+1) * 11247388635906379195609241354240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3468770041448489728299958309748735 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.lo))) = N3.frac (181777802394) 1099511627776 := root129_rdn_cert (181777802394 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((181777803092 : Int)-1) * 5623694317953189597804620677120000 < (929742598944117957402589153437891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4865429339155205717990910948540415 rfl
  have hInt84 : (929742598944117957402589153437891 : Int) * 1099511627776 ≤ (181777803092 : Int) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 758264978797983879813709728579584 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.hi))) = N3.frac (181777803092) 1099511627776 := root129_rup_cert (181777803092 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082E0.g.lo = N3.frac (90888901197) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (181777802394 : Int) * 549755813888 = (90888901197 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.lo))) = q11EdgeS003G024082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082E0.g.hi = N3.frac (45444450773) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (181777803092 : Int) * 274877906944 = (45444450773 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082E0AtanValue.hi))) = q11EdgeS003G024082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082E0.l.lo = N3.frac (1900672399141) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1900672399141 : Int) * 2199023255552 = (1900672399141 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.lo) = q11EdgeS003G024082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082E0.l.hi = N3.frac (950336199867) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (950336199867 : Int) * 1099511627776 = (950336199867 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082E0LogValue.hi) = q11EdgeS003G024082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082E0.a.lo = N3.frac (1569480183645) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1569480183645 : Int) * 1099511627776 = (1569480183645 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082E0AtanValue.lo = q11EdgeS003G024082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082E0.a.hi = N3.frac (1569480183647) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1569480183647 : Int) * 1099511627776 = (1569480183647 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082E0AtanValue.hi = q11EdgeS003G024082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082E0_exact : edge (q11EdgeS003G024082X) q11EdgeS003G024082Y = q11EdgeS003G024082E0 := by
  rw [q11EdgeS003G024082E0U_exact]
  exact q11EdgeS003G024082E0AtU_exact

end Li2Lean.P0.Q11Data
end
