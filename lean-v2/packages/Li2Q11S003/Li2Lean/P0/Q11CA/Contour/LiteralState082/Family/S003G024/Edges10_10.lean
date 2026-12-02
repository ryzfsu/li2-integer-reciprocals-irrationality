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
def q11EdgeS003G024082F01U : Rat := ((19686849307830764991301 : Rat) / 5114720186568947245000)
def q11EdgeS003G024082F01LogArgument : Rat := ((390580056321167751873760576227585350605672601 : Rat) / 26160362586895886513864876107593090025000000)
def q11EdgeS003G024082F01AtanArgument : Rat := ((19686849307830764991301 : Rat) / 1734364624850000000000)
theorem q11EdgeS003G024082F01U_exact : q11EdgeS003G024082X + frequencyEdge 1 = q11EdgeS003G024082F01U := by
  have hBridge1 : q11EdgeS003G024082X = N3.frac (12014769027977344123801) (5114720186568947245000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12014769027977344123801 : Int) * 2 + (3 : Int) * 5114720186568947245000) * (5114720186568947245000 : Int) = (19686849307830764991301 : Int) * 5114720186568947245000 * 2 := rfl
  have hBridge7 : (q11EdgeS003G024082X + frequencyEdge 1) = N3.frac (19686849307830764991301) (5114720186568947245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G024082F01U = N3.frac (19686849307830764991301) (5114720186568947245000) := rfl
  have hInt9 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (19686849307830764991301 : Int) * 5114720186568947245000 = (19686849307830764991301 : Int) * 5114720186568947245000 := rfl
  have hBridge12 : (q11EdgeS003G024082X + frequencyEdge 1) = q11EdgeS003G024082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G024082F01LogArgument_exact : q11EdgeS003G024082F01U ^ 2 + q11EdgeS003G024082Y ^ 2 = q11EdgeS003G024082F01LogArgument := by
  have hBridge1 : q11EdgeS003G024082F01U = N3.frac (19686849307830764991301) (5114720186568947245000) := rfl
  have hInt2 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (19686849307830764991301 : Int) * (19686849307830764991301 : Int) * (26160362586895886513864876107593090025000000 : Int) = (387572035669236670636238076227585350605672601 : Int) * 5114720186568947245000 * 5114720186568947245000 := rfl
  have hBridge6 : (q11EdgeS003G024082F01U * q11EdgeS003G024082F01U) = N3.frac (387572035669236670636238076227585350605672601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01U ^ 2) = (q11EdgeS003G024082F01U * q11EdgeS003G024082F01U) := pow_two q11EdgeS003G024082F01U
  have hBridge8 : (q11EdgeS003G024082F01U ^ 2) = N3.frac (387572035669236670636238076227585350605672601) (26160362586895886513864876107593090025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((387572035669236670636238076227585350605672601 : Int) * 1046414503475835460554595044303723601 + (120320826077243249500900000000000000 : Int) * 26160362586895886513864876107593090025000000) * (26160362586895886513864876107593090025000000 : Int) = (390580056321167751873760576227585350605672601 : Int) * 26160362586895886513864876107593090025000000 * 1046414503475835460554595044303723601 := rfl
  have hBridge21 : ((q11EdgeS003G024082F01U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = N3.frac (390580056321167751873760576227585350605672601) (26160362586895886513864876107593090025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G024082F01LogArgument = N3.frac (390580056321167751873760576227585350605672601) (26160362586895886513864876107593090025000000) := rfl
  have hInt23 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (390580056321167751873760576227585350605672601 : Int) * 26160362586895886513864876107593090025000000 = (390580056321167751873760576227585350605672601 : Int) * 26160362586895886513864876107593090025000000 := rfl
  have hBridge26 : ((q11EdgeS003G024082F01U ^ 2) + (q11EdgeS003G024082Y ^ 2)) = q11EdgeS003G024082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G024082F01AtanArgument_exact : q11EdgeS003G024082F01U / q11EdgeS003G024082Y = q11EdgeS003G024082F01AtanArgument := by
  have hBridge1 : q11EdgeS003G024082F01U = N3.frac (19686849307830764991301) (5114720186568947245000) := rfl
  have hBridge2 : q11EdgeS003G024082Y = N3.frac (346872924970000000) (1022944037313789449) := rfl
  have hInt3 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (346872924970000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (19686849307830764991301 : Int) * 1022944037313789449 * (1734364624850000000000 : Int) = (19686849307830764991301 : Int) * 5114720186568947245000 * (346872924970000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G024082F01U / q11EdgeS003G024082Y) = N3.frac (19686849307830764991301) (1734364624850000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G024082F01AtanArgument = N3.frac (19686849307830764991301) (1734364624850000000000) := rfl
  have hInt10 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (19686849307830764991301 : Int) * 1734364624850000000000 = (19686849307830764991301 : Int) * 1734364624850000000000 := rfl
  have hBridge13 : (q11EdgeS003G024082F01U / q11EdgeS003G024082Y) = q11EdgeS003G024082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G024082F01LogK : Int := 4
def q11EdgeS003G024082F01LogDown : Rat := ((1025997136115 : Rat) / 1099511627776)
def q11EdgeS003G024082F01LogUp : Rat := ((256499284029 : Rat) / 274877906944)
def q11EdgeS003G024082F01LogY : Rat := ((-73514491661 : Rat) / 2125508763891)
theorem q11EdgeS003G024082F01LogK_exact : logRed q11EdgeS003G024082F01LogArgument = q11EdgeS003G024082F01LogK := by
  have hBridge1 : q11EdgeS003G024082F01LogArgument = N3.frac (390580056321167751873760576227585350605672601) (26160362586895886513864876107593090025000000) := rfl
  have hInt2 : (26160362586895886513864876107593090025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (434176587788653039669608555290716184087401 : Int) * 390580056321167751873760576227585350605672601 + (-6482353428723882978680997799424050302154039 : Int) * 26160362586895886513864876107593090025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G024082F01LogArgument.num = (390580056321167751873760576227585350605672601 : Int) ∧ q11EdgeS003G024082F01LogArgument.den = (26160362586895886513864876107593090025000000 : Nat) := N3.canonical hInt2 (434176587788653039669608555290716184087401) (-6482353428723882978680997799424050302154039) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 148 ≤ 390580056321167751873760576227585350605672601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (390580056321167751873760576227585350605672601 : Nat) < 2 ^ (148 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 390580056321167751873760576227585350605672601 = 148 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 26160362586895886513864876107593090025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (26160362586895886513864876107593090025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 26160362586895886513864876107593090025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (418565801390334184221838017721489440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (390580056321167751873760576227585350605672601 : Int) * 1 * (418565801390334184221838017721489440400000000 : Int) = (390580056321167751873760576227585350605672601 : Int) * 26160362586895886513864876107593090025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS003G024082F01LogArgument / pow2z (4 : Int)) = N3.frac (390580056321167751873760576227585350605672601) (418565801390334184221838017721489440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (418565801390334184221838017721489440400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418565801390334184221838017721489440399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (390580056321167751873760576227585350605672601 : Int) * 3 ≤ (4 : Int) * 418565801390334184221838017721489440400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 502523036597833481266070342203201709782982197 rfl
  have hBridge42 : (q11EdgeS003G024082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (418565801390334184221838017721489440400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 418565801390334184221838017721489440399999999 rfl
  have hInt45 : (2 : Int) * 418565801390334184221838017721489440400000000 ≤ (390580056321167751873760576227585350605672601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 334608566182834887177605693239777171017017803 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G024082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (148 : Int) - 144 = 4 := rfl
  have he : (Nat.log2 q11EdgeS003G024082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G024082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 390580056321167751873760576227585350605672601 : Int) - (Nat.log2 26160362586895886513864876107593090025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G024082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS003G024082F01LogDown_exact : rdn (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK) = q11EdgeS003G024082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogArgument = N3.frac (390580056321167751873760576227585350605672601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (418565801390334184221838017721489440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390580056321167751873760576227585350605672601 : Int) * 1 * (418565801390334184221838017721489440400000000 : Int) = (390580056321167751873760576227585350605672601 : Int) * 26160362586895886513864876107593090025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK) = N3.frac (390580056321167751873760576227585350605672601) (418565801390334184221838017721489440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (418565801390334184221838017721489440400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1025997136115 : Int) * 418565801390334184221838017721489440400000000 ≤ (390580056321167751873760576227585350605672601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 366154853486339206811314735800768978833765376 rfl
  have hInt18 : (390580056321167751873760576227585350605672601 : Int) * 1099511627776 < ((1025997136115 : Int)+1) * 418565801390334184221838017721489440400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 52410947903994977410523281920720461566234623 rfl
  have hBridge19 : (rdn (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK)) = N3.frac (1025997136115) 1099511627776 := root129_rdn_cert (1025997136115 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F01LogDown = N3.frac (1025997136115) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025997136115 : Int) * 1099511627776 = (1025997136115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK)) = q11EdgeS003G024082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F01LogUp_exact : rup (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK) = q11EdgeS003G024082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G024082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS003G024082F01LogK]
  have hBridge8 : pow2z q11EdgeS003G024082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogArgument = N3.frac (390580056321167751873760576227585350605672601) (26160362586895886513864876107593090025000000) := rfl
  have hInt10 : (26160362586895886513864876107593090025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (418565801390334184221838017721489440400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (390580056321167751873760576227585350605672601 : Int) * 1 * (418565801390334184221838017721489440400000000 : Int) = (390580056321167751873760576227585350605672601 : Int) * 26160362586895886513864876107593090025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK) = N3.frac (390580056321167751873760576227585350605672601) (418565801390334184221838017721489440400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (418565801390334184221838017721489440400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1025997136116 : Int)-1) * 418565801390334184221838017721489440400000000 < (390580056321167751873760576227585350605672601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 366154853486339206811314735800768978833765375 rfl
  have hInt18 : (390580056321167751873760576227585350605672601 : Int) * 1099511627776 ≤ (1025997136116 : Int) * 418565801390334184221838017721489440400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52410947903994977410523281920720461566234624 rfl
  have hBridge19 : (rup (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK)) = N3.frac (1025997136116) 1099511627776 := root129_rup_cert (1025997136116 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G024082F01LogUp = N3.frac (256499284029) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1025997136116 : Int) * 274877906944 = (256499284029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G024082F01LogArgument / pow2z q11EdgeS003G024082F01LogK)) = q11EdgeS003G024082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G024082F01LogY_exact : logCoordinate q11EdgeS003G024082F01LogDown = q11EdgeS003G024082F01LogY := by
  have hBridge1 : q11EdgeS003G024082F01LogDown = N3.frac (1025997136115) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1025997136115 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-73514491661 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G024082F01LogDown - (1 : Rat)) = N3.frac (-73514491661) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1025997136115 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2125508763891 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G024082F01LogDown + (1 : Rat)) = N3.frac (2125508763891) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-73514491661 : Int) * 1099511627776 * (2125508763891 : Int) = (-73514491661 : Int) * 1099511627776 * (2125508763891 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G024082F01LogDown - (1 : Rat)) / (q11EdgeS003G024082F01LogDown + (1 : Rat))) = N3.frac (-73514491661) (2125508763891) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G024082F01LogDown = ((q11EdgeS003G024082F01LogDown - (1 : Rat)) / (q11EdgeS003G024082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G024082F01LogDown = N3.frac (-73514491661) (2125508763891) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt23 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-73514491661 : Int) * 2125508763891 = (-73514491661 : Int) * 2125508763891 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G024082F01LogDown = q11EdgeS003G024082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G024082F01LogH0 : Rat := ((241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924 : Rat) / 241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795)
def q11EdgeS003G024082F01LogH1 : Rat := ((17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049 : Rat) / 53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195)
def q11EdgeS003G024082F01LogH2 : Rat := ((2368744095710283588160360131977150077213387642044598441094784693187576726304 : Rat) / 11833599715983660953368045383325619962134245557014499183952237536838588504595)
def q11EdgeS003G024082F01LogH3 : Rat := ((74907846310169740411840717488598669354314796065037 : Rat) / 523867034556110726697847353723713724166967620376799)
def q11EdgeS003G024082F01LogH4 : Rat := ((1842381554944795992107740 : Rat) / 16565220853050638213352897)
def q11EdgeS003G024082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F01LogP1 : Rat := ((5404380484175238538921 : Rat) / 4517787505377446785459881)
def q11EdgeS003G024082F01LogP2 : Rat := ((29207328417734185735609362181051166831844241 : Rat) / 20410403943744573767448598197027807435076660534161)
def q11EdgeS003G024082F01LogP3 : Rat := ((157847515695699482446867962272622424861663246135747245288688203961 : Rat) / 92209867916755799636634119870069765938708406937775318316510941845495494841)
def q11EdgeS003G024082F01LogP4 : Rat := ((853068033301382933687577774378093948144388151607978799993701821940780218834853284866081 : Rat) / 416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921)
def q11EdgeS003G024082F01LogP5 : Rat := ((4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601 : Rat) / 1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401)
def q11EdgeS003G024082F01LogP6 : Rat := ((24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521 : Rat) / 8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281)
theorem q11EdgeS003G024082F01LogH6_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 6 0 = q11EdgeS003G024082F01LogH6 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G024082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G024082F01LogH5_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 5 1 = q11EdgeS003G024082F01LogH5 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5404380484175238538921 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4517787505377446785459881 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH6)) = q11EdgeS003G024082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 5 0 q11EdgeS003G024082F01LogH6 q11EdgeS003G024082F01LogH5 q11EdgeS003G024082F01LogH6_exact hBridge32
theorem q11EdgeS003G024082F01LogH4_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 4 2 = q11EdgeS003G024082F01LogH4 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH4 = N3.frac (1842381554944795992107740) (16565220853050638213352897) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49695662559151914640058691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5404380484175238538921 : Int) * (1 : Int) * (49695662559151914640058691 : Int) = (5404380484175238538921 : Int) * 4517787505377446785459881 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH5) = N3.frac (5404380484175238538921) (49695662559151914640058691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49695662559151914640058691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16565220853050638213352897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49695662559151914640058691 + (5404380484175238538921 : Int) * 9) * (16565220853050638213352897 : Int) = (1842381554944795992107740 : Int) * 9 * 49695662559151914640058691 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH5)) = N3.frac (1842381554944795992107740) (16565220853050638213352897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16565220853050638213352897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16565220853050638213352897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1842381554944795992107740 : Int) * 16565220853050638213352897 = (1842381554944795992107740 : Int) * 16565220853050638213352897 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH5)) = q11EdgeS003G024082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 4 1 q11EdgeS003G024082F01LogH5 q11EdgeS003G024082F01LogH4 q11EdgeS003G024082F01LogH5_exact hBridge32
theorem q11EdgeS003G024082F01LogH3_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 3 3 = q11EdgeS003G024082F01LogH3 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH3 = N3.frac (74907846310169740411840717488598669354314796065037) (523867034556110726697847353723713724166967620376799) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F01LogH4 = N3.frac (1842381554944795992107740) (16565220853050638213352897) := rfl
  have hInt19 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16565220853050638213352897 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74838147793730103813978193389101960595281088625257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5404380484175238538921 : Int) * (1842381554944795992107740 : Int) * (74838147793730103813978193389101960595281088625257 : Int) = (9956930919948085408932014213815537004815348540 : Int) * 4517787505377446785459881 * 16565220853050638213352897 := rfl
  have hBridge23 : ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH4) = N3.frac (9956930919948085408932014213815537004815348540) (74838147793730103813978193389101960595281088625257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74838147793730103813978193389101960595281088625257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (523867034556110726697847353723713724166967620376799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 74838147793730103813978193389101960595281088625257 + (9956930919948085408932014213815537004815348540 : Int) * 7) * (523867034556110726697847353723713724166967620376799 : Int) = (74907846310169740411840717488598669354314796065037 : Int) * 7 * 74838147793730103813978193389101960595281088625257 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH4)) = N3.frac (74907846310169740411840717488598669354314796065037) (523867034556110726697847353723713724166967620376799) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (523867034556110726697847353723713724166967620376799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (523867034556110726697847353723713724166967620376799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74907846310169740411840717488598669354314796065037 : Int) * 523867034556110726697847353723713724166967620376799 = (74907846310169740411840717488598669354314796065037 : Int) * 523867034556110726697847353723713724166967620376799 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH4)) = q11EdgeS003G024082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 3 2 q11EdgeS003G024082F01LogH4 q11EdgeS003G024082F01LogH3 q11EdgeS003G024082F01LogH4_exact hBridge32
theorem q11EdgeS003G024082F01LogH2_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 2 4 = q11EdgeS003G024082F01LogH2 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH2 = N3.frac (2368744095710283588160360131977150077213387642044598441094784693187576726304) (11833599715983660953368045383325619962134245557014499183952237536838588504595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F01LogH3 = N3.frac (74907846310169740411840717488598669354314796065037) (523867034556110726697847353723713724166967620376799) := rfl
  have hInt19 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (523867034556110726697847353723713724166967620376799 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2366719943196732190673609076665123992426849111402899836790447507367717700919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5404380484175238538921 : Int) * (74907846310169740411840717488598669354314796065037 : Int) * (2366719943196732190673609076665123992426849111402899836790447507367717700919 : Int) = (404830502710279497350211062405216957307706128339720860867437163971805077 : Int) * 4517787505377446785459881 * 523867034556110726697847353723713724166967620376799 := rfl
  have hBridge23 : ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH3) = N3.frac (404830502710279497350211062405216957307706128339720860867437163971805077) (2366719943196732190673609076665123992426849111402899836790447507367717700919) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2366719943196732190673609076665123992426849111402899836790447507367717700919 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11833599715983660953368045383325619962134245557014499183952237536838588504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2366719943196732190673609076665123992426849111402899836790447507367717700919 + (404830502710279497350211062405216957307706128339720860867437163971805077 : Int) * 5) * (11833599715983660953368045383325619962134245557014499183952237536838588504595 : Int) = (2368744095710283588160360131977150077213387642044598441094784693187576726304 : Int) * 5 * 2366719943196732190673609076665123992426849111402899836790447507367717700919 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH3)) = N3.frac (2368744095710283588160360131977150077213387642044598441094784693187576726304) (11833599715983660953368045383325619962134245557014499183952237536838588504595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11833599715983660953368045383325619962134245557014499183952237536838588504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11833599715983660953368045383325619962134245557014499183952237536838588504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2368744095710283588160360131977150077213387642044598441094784693187576726304 : Int) * 11833599715983660953368045383325619962134245557014499183952237536838588504595 = (2368744095710283588160360131977150077213387642044598441094784693187576726304 : Int) * 11833599715983660953368045383325619962134245557014499183952237536838588504595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH3)) = q11EdgeS003G024082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 2 3 q11EdgeS003G024082F01LogH3 q11EdgeS003G024082F01LogH2 q11EdgeS003G024082F01LogH3_exact hBridge32
theorem q11EdgeS003G024082F01LogH1_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 1 5 = q11EdgeS003G024082F01LogH1 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH1 = N3.frac (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049) (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F01LogH2 = N3.frac (2368744095710283588160360131977150077213387642044598441094784693187576726304) (11833599715983660953368045383325619962134245557014499183952237536838588504595) := rfl
  have hInt19 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11833599715983660953368045383325619962134245557014499183952237536838588504595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5404380484175238538921 : Int) * (2368744095710283588160360131977150077213387642044598441094784693187576726304 : Int) * (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) = (12801594362861979996369359239372761015007979786681022058202170769982471764197213258842097268477984 : Int) * 4517787505377446785459881 * 11833599715983660953368045383325619962134245557014499183952237536838588504595 := rfl
  have hBridge23 : ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH2) = N3.frac (12801594362861979996369359239372761015007979786681022058202170769982471764197213258842097268477984) (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 + (12801594362861979996369359239372761015007979786681022058202170769982471764197213258842097268477984 : Int) * 3) * (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) = (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049 : Int) * 3 * 53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH2)) = N3.frac (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049) (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049 : Int) * 53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 = (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049 : Int) * 53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH2)) = q11EdgeS003G024082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 1 4 q11EdgeS003G024082F01LogH2 q11EdgeS003G024082F01LogH1 q11EdgeS003G024082F01LogH2_exact hBridge32
theorem q11EdgeS003G024082F01LogH0_exact : hsum (q11EdgeS003G024082F01LogY ^ 2) 0 6 = q11EdgeS003G024082F01LogH0 := by
  have hBridge1 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt2 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge6 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge8 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G024082F01LogH0 = N3.frac (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924) (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G024082F01LogH1 = N3.frac (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049) (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195) := rfl
  have hInt19 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (5404380484175238538921 : Int) * (17833364574532557450829548262381541709639963197070158246989545889801526771413233656975911229654029049 : Int) * (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) = (96378287473785809661958606413979777714324407485760936780428740077998492585319309501190086524031117047561848254867651116129 : Int) * 4517787505377446785459881 * 53461688940509086412499536709426506845874865651850431674794031157094632898947109331151207397156653195 := rfl
  have hBridge23 : ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH1) = N3.frac (96378287473785809661958606413979777714324407485760936780428740077998492585319309501190086524031117047561848254867651116129) (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 + (96378287473785809661958606413979777714324407485760936780428740077998492585319309501190086524031117047561848254867651116129 : Int) * 1) * (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) = (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924 : Int) * 1 * 241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH1)) = N3.frac (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924) (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924 : Int) * 241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 = (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924 : Int) * 241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G024082F01LogY ^ 2) * q11EdgeS003G024082F01LogH1)) = q11EdgeS003G024082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 0 5 q11EdgeS003G024082F01LogH1 q11EdgeS003G024082F01LogH0 q11EdgeS003G024082F01LogH1_exact hBridge32
theorem q11EdgeS003G024082F01LogP0_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F01LogP0 := by
  have hBridge1 : q11EdgeS003G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G024082F01LogP1_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F01LogP1 := by
  have hBridge1 : q11EdgeS003G024082F01LogP1 = N3.frac (5404380484175238538921) (4517787505377446785459881) := rfl
  have hBridge2 : q11EdgeS003G024082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt4 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge8 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge10 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (5404380484175238538921 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 1 * 4517787505377446785459881 := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogP0 * (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5404380484175238538921 : Int) * 4517787505377446785459881 = (5404380484175238538921 : Int) * 4517787505377446785459881 := rfl
  have hBridge19 : (q11EdgeS003G024082F01LogP0 * (q11EdgeS003G024082F01LogY ^ 2)) = q11EdgeS003G024082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 0 q11EdgeS003G024082F01LogP0 q11EdgeS003G024082F01LogP1 q11EdgeS003G024082F01LogP0_exact hBridge19
theorem q11EdgeS003G024082F01LogP2_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F01LogP2 := by
  have hBridge1 : q11EdgeS003G024082F01LogP2 = N3.frac (29207328417734185735609362181051166831844241) (20410403943744573767448598197027807435076660534161) := rfl
  have hBridge2 : q11EdgeS003G024082F01LogP1 = N3.frac (5404380484175238538921) (4517787505377446785459881) := rfl
  have hBridge3 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt4 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge8 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge10 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge9.trans hBridge8
  have hInt11 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20410403943744573767448598197027807435076660534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5404380484175238538921 : Int) * (5404380484175238538921 : Int) * (20410403943744573767448598197027807435076660534161 : Int) = (29207328417734185735609362181051166831844241 : Int) * 4517787505377446785459881 * 4517787505377446785459881 := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogP1 * (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (29207328417734185735609362181051166831844241) (20410403943744573767448598197027807435076660534161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20410403943744573767448598197027807435076660534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20410403943744573767448598197027807435076660534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (29207328417734185735609362181051166831844241 : Int) * 20410403943744573767448598197027807435076660534161 = (29207328417734185735609362181051166831844241 : Int) * 20410403943744573767448598197027807435076660534161 := rfl
  have hBridge19 : (q11EdgeS003G024082F01LogP1 * (q11EdgeS003G024082F01LogY ^ 2)) = q11EdgeS003G024082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 1 q11EdgeS003G024082F01LogP1 q11EdgeS003G024082F01LogP2 q11EdgeS003G024082F01LogP1_exact hBridge19
theorem q11EdgeS003G024082F01LogP3_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F01LogP3 := by
  have hBridge1 : q11EdgeS003G024082F01LogP3 = N3.frac (157847515695699482446867962272622424861663246135747245288688203961) (92209867916755799636634119870069765938708406937775318316510941845495494841) := rfl
  have hBridge2 : q11EdgeS003G024082F01LogP2 = N3.frac (29207328417734185735609362181051166831844241) (20410403943744573767448598197027807435076660534161) := rfl
  have hBridge3 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt4 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge8 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge10 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge9.trans hBridge8
  have hInt11 : (20410403943744573767448598197027807435076660534161 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (92209867916755799636634119870069765938708406937775318316510941845495494841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29207328417734185735609362181051166831844241 : Int) * (5404380484175238538921 : Int) * (92209867916755799636634119870069765938708406937775318316510941845495494841 : Int) = (157847515695699482446867962272622424861663246135747245288688203961 : Int) * 20410403943744573767448598197027807435076660534161 * 4517787505377446785459881 := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogP2 * (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (157847515695699482446867962272622424861663246135747245288688203961) (92209867916755799636634119870069765938708406937775318316510941845495494841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (92209867916755799636634119870069765938708406937775318316510941845495494841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (92209867916755799636634119870069765938708406937775318316510941845495494841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (157847515695699482446867962272622424861663246135747245288688203961 : Int) * 92209867916755799636634119870069765938708406937775318316510941845495494841 = (157847515695699482446867962272622424861663246135747245288688203961 : Int) * 92209867916755799636634119870069765938708406937775318316510941845495494841 := rfl
  have hBridge19 : (q11EdgeS003G024082F01LogP2 * (q11EdgeS003G024082F01LogY ^ 2)) = q11EdgeS003G024082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 2 q11EdgeS003G024082F01LogP2 q11EdgeS003G024082F01LogP3 q11EdgeS003G024082F01LogP2_exact hBridge19
theorem q11EdgeS003G024082F01LogP4_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F01LogP4 := by
  have hBridge1 : q11EdgeS003G024082F01LogP4 = N3.frac (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081) (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921) := rfl
  have hBridge2 : q11EdgeS003G024082F01LogP3 = N3.frac (157847515695699482446867962272622424861663246135747245288688203961) (92209867916755799636634119870069765938708406937775318316510941845495494841) := rfl
  have hBridge3 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt4 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge8 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge10 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge9.trans hBridge8
  have hInt11 : (92209867916755799636634119870069765938708406937775318316510941845495494841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (157847515695699482446867962272622424861663246135747245288688203961 : Int) * (5404380484175238538921 : Int) * (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 : Int) = (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081 : Int) * 92209867916755799636634119870069765938708406937775318316510941845495494841 * 4517787505377446785459881 := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogP3 * (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081) (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081 : Int) * 416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 = (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081 : Int) * 416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 := rfl
  have hBridge19 : (q11EdgeS003G024082F01LogP3 * (q11EdgeS003G024082F01LogY ^ 2)) = q11EdgeS003G024082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 3 q11EdgeS003G024082F01LogP3 q11EdgeS003G024082F01LogP4 q11EdgeS003G024082F01LogP3_exact hBridge19
theorem q11EdgeS003G024082F01LogP5_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F01LogP5 := by
  have hBridge1 : q11EdgeS003G024082F01LogP5 = N3.frac (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601) (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401) := rfl
  have hBridge2 : q11EdgeS003G024082F01LogP4 = N3.frac (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081) (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921) := rfl
  have hBridge3 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt4 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge8 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge10 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge9.trans hBridge8
  have hInt11 : (416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (853068033301382933687577774378093948144388151607978799993701821940780218834853284866081 : Int) * (5404380484175238538921 : Int) * (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 : Int) = (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601 : Int) * 416584589146824049967528857476050702695128823261172194868524918107230905706081371411567849847973921 * 4517787505377446785459881 := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogP4 * (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601) (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601 : Int) * 1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 = (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601 : Int) * 1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 := rfl
  have hBridge19 : (q11EdgeS003G024082F01LogP4 * (q11EdgeS003G024082F01LogY ^ 2)) = q11EdgeS003G024082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 4 q11EdgeS003G024082F01LogP4 q11EdgeS003G024082F01LogP5 q11EdgeS003G024082F01LogP4_exact hBridge19
theorem q11EdgeS003G024082F01LogP6_exact : (q11EdgeS003G024082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F01LogP6 := by
  have hBridge1 : q11EdgeS003G024082F01LogP6 = N3.frac (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521) (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281) := rfl
  have hBridge2 : q11EdgeS003G024082F01LogP5 = N3.frac (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601) (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401) := rfl
  have hBridge3 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hInt4 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge8 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge10 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge9.trans hBridge8
  have hInt11 : (1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4610304230847746412787756794429261930339609513572688764204987491088834809683368337868939044594533435591238601 : Int) * (5404380484175238538921 : Int) * (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 : Int) = (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521 : Int) * 1882040651780318817422391496094581413954698512828887976337348191460685394129062320751915469237598333760260834601230079763401 * 4517787505377446785459881 := rfl
  have hBridge15 : (q11EdgeS003G024082F01LogP5 * (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521) (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521 : Int) * 8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 = (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521 : Int) * 8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 := rfl
  have hBridge19 : (q11EdgeS003G024082F01LogP5 * (q11EdgeS003G024082F01LogY ^ 2)) = q11EdgeS003G024082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01LogY ^ 2) 5 q11EdgeS003G024082F01LogP5 q11EdgeS003G024082F01LogP6 q11EdgeS003G024082F01LogP5_exact hBridge19
def q11EdgeS003G024082F01LogPositive : QI := ⟨((743101517231 : Rat) / 274877906944), ((1486203034463 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082F01LogPositive_exact : logPos q11EdgeS003G024082F01LogArgument q11EdgeS003G024082F01LogK = q11EdgeS003G024082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G024082F01LogArgument q11EdgeS003G024082F01LogK q11EdgeS003G024082F01LogDown q11EdgeS003G024082F01LogUp q11EdgeS003G024082F01LogY q11EdgeS003G024082F01LogH0 q11EdgeS003G024082F01LogP6 q11EdgeS003G024082F01LogPositive
    q11EdgeS003G024082F01LogDown_exact q11EdgeS003G024082F01LogUp_exact q11EdgeS003G024082F01LogY_exact q11EdgeS003G024082F01LogH0_exact q11EdgeS003G024082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01LogDown = N3.frac (1025997136115) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G024082F01LogUp = N3.frac (256499284029) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G024082F01LogY = N3.frac (-73514491661) (2125508763891) := rfl
  have hBridge7 : q11EdgeS003G024082F01LogH0 = N3.frac (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924) (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795) := rfl
  have hBridge8 : q11EdgeS003G024082F01LogP6 = N3.frac (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521) (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1025997136115 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1025997136114 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G024082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2125508763891 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2125508763890 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-73514491661 : Int) * 1 < (0 : Int) * 2125508763891 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73514491660 rfl
  have hBridge16 : q11EdgeS003G024082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G024082F01LogY) = N3.frac (73514491661) (2125508763891) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-73514491661) (2125508763891))
  have hInt18 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-73514491661 : Int) * (241624928599281367378868867271885261235233966887193051233406779977532624072481650472663675305349150616281035622079394554085924 : Int) * (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) = (-17762933798601590492766532770671524856826414018112503692595428491279183859731900153248150466692701761674025204071799598426278473375479764 : Int) * 2125508763891 * 241528550311807581569206908665471281457519642479707290296626351237454625579896331163162485218825119499233473773824526902969795 := rfl
  have hBridge22 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0) = N3.frac (-17762933798601590492766532770671524856826414018112503692595428491279183859731900153248150466692701761674025204071799598426278473375479764) (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-17762933798601590492766532770671524856826414018112503692595428491279183859731900153248150466692701761674025204071799598426278473375479764 : Int) * (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) = (-35525867597203180985533065541343049713652828036225007385190856982558367719463800306496300933385403523348050408143599196852556946750959528 : Int) * 1 * 513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) = N3.frac (-35525867597203180985533065541343049713652828036225007385190856982558367719463800306496300933385403523348050408143599196852556946750959528) (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18072477796358089888029083453661332228681114644545759488035385273348373614340591823155257438754228075572847420133439945921365048687404414675265280649712942618371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73514491661 : Int) * (24915838211304094466046224632534348545984427560094093525167661670073377847832138984027650892554327345357916598748553996227936089521 : Int) * (18072477796358089888029083453661332228681114644545759488035385273348373614340591823155257438754228075572847420133439945921365048687404414675265280649712942618371 : Int) = (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * 2125508763891 * 8502659741225550552386557209166824665457036211533859587084053052787382154070674289606909819507750214056135594209932284094899957633742558427457615281 := rfl
  have hBridge32 : ((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) = N3.frac (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381) (18072477796358089888029083453661332228681114644545759488035385273348373614340591823155257438754228075572847420133439945921365048687404414675265280649712942618371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2125508763891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-73514491661 : Int) * (-73514491661 : Int) * (4517787505377446785459881 : Int) = (5404380484175238538921 : Int) * 2125508763891 * 2125508763891 := rfl
  have hBridge37 : (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) = N3.frac (5404380484175238538921) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G024082F01LogY ^ 2) = (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogY) := pow_two q11EdgeS003G024082F01LogY
  have hBridge39 : (q11EdgeS003G024082F01LogY ^ 2) = N3.frac (5404380484175238538921) (4517787505377446785459881) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4517787505377446785459881 - (5404380484175238538921 : Int) * 1) * (4517787505377446785459881 : Int) = (4512383124893271546920960 : Int) * 1 * 4517787505377446785459881 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2)) = N3.frac (4512383124893271546920960) (4517787505377446785459881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18072477796358089888029083453661332228681114644545759488035385273348373614340591823155257438754228075572847420133439945921365048687404414675265280649712942618371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4517787505377446785459881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18050858686077433180119099186009508506042617730330349211914067310377279045050663432215337439088853408503578169937441567104474574126735689347326865914060980879360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4512383124893271546920960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * 4517787505377446785459881 * (18050858686077433180119099186009508506042617730330349211914067310377279045050663432215337439088853408503578169937441567104474574126735689347326865914060980879360 : Int) = (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * 18072477796358089888029083453661332228681114644545759488035385273348373614340591823155257438754228075572847420133439945921365048687404414675265280649712942618371 * (4512383124893271546920960 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))) = N3.frac (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381) (18050858686077433180119099186009508506042617730330349211914067310377279045050663432215337439088853408503578169937441567104474574126735689347326865914060980879360) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18050858686077433180119099186009508506042617730330349211914067310377279045050663432215337439088853408503578169937441567104474574126735689347326865914060980879360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * (9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 : Int) = (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * 1 * 18050858686077433180119099186009508506042617730330349211914067310377279045050663432215337439088853408503578169937441567104474574126735689347326865914060980879360 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2)))) = N3.frac (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381) (9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS003G024082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS003G024082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G024082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G024082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((256499284029 : Int) * 1099511627776 - (1025997136115 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS003G024082F01LogUp - q11EdgeS003G024082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1025997136115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1025997136115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1025997136115 : Int) = (1 : Int) * 1099511627776 * (1025997136115 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G024082F01LogUp - q11EdgeS003G024082F01LogDown) / q11EdgeS003G024082F01LogDown) = N3.frac (1) (1025997136115) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-35525867597203180985533065541343049713652828036225007385190856982558367719463800306496300933385403523348050408143599196852556946750959528 : Int) * 9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 - (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * 513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345) * (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 : Int) = (-6870271090406241885112712136106031600148915080874224912986257370766350161671427959897643077834009097603022935364607514997356362502036073670781119001932714181343 : Int) * 513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 * 9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) = N3.frac (-6870271090406241885112712136106031600148915080874224912986257370766350161671427959897643077834009097603022935364607514997356362502036073670781119001932714181343) (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G024082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-6870271090406241885112712136106031600148915080874224912986257370766350161671427959897643077834009097603022935364607514997356362502036073670781119001932714181343 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480) * (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 : Int) = (25595814573124536134083053695447898362809182768296353684592850735534039962573952651152433003270501835871307483848491969714542938927746591859105906332535001082698260768374884689 : Int) * 99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogK : Rat) * L2.lo)) = N3.frac (25595814573124536134083053695447898362809182768296353684592850735534039962573952651152433003270501835871307483848491969714542938927746591859105906332535001082698260768374884689) (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (14182817539060840355807863646150328111890628216688131523646767172439290678254092696740622273569813392395668562093704088439230022528149470201471108932476484976640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-35525867597203180985533065541343049713652828036225007385190856982558367719463800306496300933385403523348050408143599196852556946750959528 : Int) * 9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 + (1831675180411740008559311428388979155479839674902395814831292157471478669052557908269093753734104304619778826859034055791506833108332503984381 : Int) * 513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345) * (14182817539060840355807863646150328111890628216688131523646767172439290678254092696740622273569813392395668562093704088439230022528149470201471108932476484976640 : Int) = (-981467298629463120687979738149678773120580522330954784632826360416234605054714356503587479811105016526137193316330401908888881657612406608232970088373946646423 : Int) * 513371050417635335323007130506763199883732324113894896649883374546219779437525679910539476191848538390116101763011737089069203467359672345 * 9025429343038716590059549593004754253021308865165174605957033655188639522525331716107668719544426704251789084968720783552237287063367844673663432957030490439680 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) = N3.frac (-981467298629463120687979738149678773120580522330954784632826360416234605054714356503587479811105016526137193316330401908888881657612406608232970088373946646423) (14182817539060840355807863646150328111890628216688131523646767172439290678254092696740622273569813392395668562093704088439230022528149470201471108932476484976640) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (14182817539060840355807863646150328111890628216688131523646767172439290678254092696740622273569813392395668562093704088439230022528149470201471108932476484976640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1025997136115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-981467298629463120687979738149678773120580522330954784632826360416234605054714356503587479811105016526137193316330401908888881657612406608232970088373946646423 : Int) * 1025997136115 + (1 : Int) * 14182817539060840355807863646150328111890628216688131523646767172439290678254092696740622273569813392395668562093704088439230022528149470201471108932476484976640) * (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 : Int) = (-6870271090309477712364812019820704241420050043685631438436286889547660653958793524947374949417808532564216504510124873666380451871573275091726497482918947487009 : Int) * 14182817539060840355807863646150328111890628216688131523646767172439290678254092696740622273569813392395668562093704088439230022528149470201471108932476484976640 * 1025997136115 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogUp - q11EdgeS003G024082F01LogDown) / q11EdgeS003G024082F01LogDown)) = N3.frac (-6870271090309477712364812019820704241420050043685631438436286889547660653958793524947374949417808532564216504510124873666380451871573275091726497482918947487009) (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G024082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6870271090309477712364812019820704241420050043685631438436286889547660653958793524947374949417808532564216504510124873666380451871573275091726497482918947487009 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480) * (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 : Int) = (25595814573133764284750722897048834383535528328301618220657276020042359549363536230766935744836903809647890569339141900317384757772454702006138936093830505830086641872854611631 : Int) * 99279722773425882490655045523052296783234397516816920665527370207075034747778648877184355914988693746769679934655928619074610157697046291410297762527335394836480 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogUp - q11EdgeS003G024082F01LogDown) / q11EdgeS003G024082F01LogDown)) + ((q11EdgeS003G024082F01LogK : Rat) * L2.hi)) = N3.frac (25595814573133764284750722897048834383535528328301618220657276020042359549363536230766935744836903809647890569339141900317384757772454702006138936093830505830086641872854611631) (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2972406068924 : Int) * 9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 ≤ (25595814573124536134083053695447898362809182768296353684592850735534039962573952651152433003270501835871307483848491969714542938927746591859105906332535001082698260768374884689 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2161255220778416585317908959360258063589098020537539603316181402711241826479864329011676359816186910228103333862788823036198549114825591635730072694330735679989966598689521664 rfl
  have hInt115 : (25595814573124536134083053695447898362809182768296353684592850735534039962573952651152433003270501835871307483848491969714542938927746591859105906332535001082698260768374884689 : Int) * 1099511627776 < ((2972406068924 : Int)+1) * 9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7306796954116477298449700209937179297482907968233605327096813955476913800558962506352127114132167214486717521721921166423278890545918721738817672297671312320010033401310478335 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogK : Rat) * L2.lo))) = N3.frac (2972406068924) 1099511627776 := root129_rdn_cert (2972406068924 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2972406068926 : Int)-1) * 9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 < (25595814573133764284750722897048834383535528328301618220657276020042359549363536230766935744836903809647890569339141900317384757772454702006138936093830505830086641872854611631 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2839662007854667769697769104119101231775785209448096048577570729961833822583837450137163064497967264646355303590124042966247060807070527940255475054863280735935262189112262655 rfl
  have hInt119 : (25595814573133764284750722897048834383535528328301618220657276020042359549363536230766935744836903809647890569339141900317384757772454702006138936093830505830086641872854611631 : Int) * 1099511627776 ≤ (2972406068926 : Int) * 9468052174894893883767609169297437361072005988771144930412995358188155627038826835363803473948354124714820855584709989459477439660744313374547744992002048000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6628390167040226114069840065178336129296220779323048881835424628226321804454989385226640409450386860068465551994585946493230378853673785434292269937138767264064737810887737344 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogUp - q11EdgeS003G024082F01LogDown) / q11EdgeS003G024082F01LogDown)) + ((q11EdgeS003G024082F01LogK : Rat) * L2.hi))) = N3.frac (2972406068926) 1099511627776 := root129_rup_cert (2972406068926 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G024082F01LogPositive.lo = N3.frac (743101517231) (274877906944) := rfl
  have hBridge122 : q11EdgeS003G024082F01LogPositive.hi = N3.frac (1486203034463) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2972406068924 : Int) * 274877906944 = (743101517231 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogK : Rat) * L2.lo))) = q11EdgeS003G024082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2972406068926 : Int) * 549755813888 = (1486203034463 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G024082F01LogY * q11EdgeS003G024082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS003G024082F01LogY) * q11EdgeS003G024082F01LogP6) / ((1 : Rat) - (q11EdgeS003G024082F01LogY ^ 2))))) + ((q11EdgeS003G024082F01LogUp - q11EdgeS003G024082F01LogDown) / q11EdgeS003G024082F01LogDown)) + ((q11EdgeS003G024082F01LogK : Rat) * L2.hi))) = q11EdgeS003G024082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G024082F01LogValue : QI := ⟨((743101517231 : Rat) / 274877906944), ((1486203034463 : Rat) / 549755813888)⟩
theorem q11EdgeS003G024082F01LogValue_exact : logI q11EdgeS003G024082F01LogArgument = q11EdgeS003G024082F01LogValue := by
  refine q11LogI082_exact q11EdgeS003G024082F01LogArgument q11EdgeS003G024082F01LogK q11EdgeS003G024082F01LogPositive q11EdgeS003G024082F01LogValue q11EdgeS003G024082F01LogK_exact q11EdgeS003G024082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01LogArgument = N3.frac (390580056321167751873760576227585350605672601) (26160362586895886513864876107593090025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (26160362586895886513864876107593090025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26160362586895886513864876107593090024999999 rfl
  have hInt7 : (0 : Int) * 26160362586895886513864876107593090025000000 < (390580056321167751873760576227585350605672601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 390580056321167751873760576227585350605672600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G024082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F01LogPositive.lo = N3.frac (743101517231) (274877906944) := rfl
  have hBridge10 : q11EdgeS003G024082F01LogPositive.hi = N3.frac (1486203034463) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G024082F01LogValue.lo = N3.frac (743101517231) (274877906944) := rfl
  have hBridge12 : q11EdgeS003G024082F01LogValue.hi = N3.frac (1486203034463) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (743101517231 : Int) * 274877906944 = (743101517231 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS003G024082F01LogPositive.lo = q11EdgeS003G024082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1486203034463 : Int) * 549755813888 = (1486203034463 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G024082F01LogPositive.hi = q11EdgeS003G024082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G024082F01AtanMagnitude : Rat := ((19686849307830764991301 : Rat) / 1734364624850000000000)
def q11EdgeS003G024082F01AtanReduced : Rat := ((1734364624850000000000 : Rat) / 19686849307830764991301)
def q11EdgeS003G024082F01AtanRatio : Rat := ((1734364624850000000000 : Rat) / 19686849307830764991301)
def q11EdgeS003G024082F01AtanDown : Rat := ((48432180335 : Rat) / 549755813888)
def q11EdgeS003G024082F01AtanUp : Rat := ((96864360671 : Rat) / 1099511627776)
def q11EdgeS003G024082F01AtanIndex : Nat := 0
theorem q11EdgeS003G024082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G024082F01AtanArgument = q11EdgeS003G024082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G024082F01AtanArgument = N3.frac (19686849307830764991301) (1734364624850000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (0 : Int) * 1734364624850000000000 ≤ (19686849307830764991301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19686849307830764991301 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G024082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G024082F01AtanMagnitude = N3.frac (19686849307830764991301) (1734364624850000000000) := rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19686849307830764991301 : Int) * 1734364624850000000000 = (19686849307830764991301 : Int) * 1734364624850000000000 := rfl
  have hBridge11 : q11EdgeS003G024082F01AtanArgument = q11EdgeS003G024082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G024082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G024082F01AtanMagnitude = q11EdgeS003G024082F01AtanReduced := by
  have hBridge1 : q11EdgeS003G024082F01AtanMagnitude = N3.frac (19686849307830764991301) (1734364624850000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt5 : (1 : Int) * 1734364624850000000000 < (19686849307830764991301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17952484682980764991300 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1734364624850000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1734364624850000000000 * (19686849307830764991301 : Int) = (1734364624850000000000 : Int) * 1 * (19686849307830764991301 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G024082F01AtanMagnitude) = N3.frac (1734364624850000000000) (19686849307830764991301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G024082F01AtanReduced = N3.frac (1734364624850000000000) (19686849307830764991301) := rfl
  have hInt14 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1734364624850000000000 : Int) * 19686849307830764991301 = (1734364624850000000000 : Int) * 19686849307830764991301 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G024082F01AtanMagnitude) = q11EdgeS003G024082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G024082F01AtanIndex_exact : atIdx q11EdgeS003G024082F01AtanReduced = q11EdgeS003G024082F01AtanIndex := by
  have hBridge1 : q11EdgeS003G024082F01AtanReduced = N3.frac (1734364624850000000000) (19686849307830764991301) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (19686849307830764991301 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19686849307830764991300 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1734364624850000000000 : Int) * 8 < (1 : Int) * 19686849307830764991301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5811932309030764991300 rfl
  have hBridge13 : q11EdgeS003G024082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G024082F01AtanIndex]
theorem q11EdgeS003G024082F01AtanRatio_exact : (q11EdgeS003G024082F01AtanReduced - (q11EdgeS003G024082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G024082F01AtanReduced * ((q11EdgeS003G024082F01AtanIndex : Rat) / 4)) = q11EdgeS003G024082F01AtanRatio := by
  have hBridge1 : q11EdgeS003G024082F01AtanReduced = N3.frac (1734364624850000000000) (19686849307830764991301) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G024082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G024082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G024082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1734364624850000000000 : Int) * 1 - (0 : Int) * 19686849307830764991301) * (19686849307830764991301 : Int) = (1734364624850000000000 : Int) * 19686849307830764991301 * 1 := rfl
  have hBridge16 : (q11EdgeS003G024082F01AtanReduced - ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (1734364624850000000000) (19686849307830764991301) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1734364624850000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 19686849307830764991301 * 1 := rfl
  have hBridge22 : (q11EdgeS003G024082F01AtanReduced * ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G024082F01AtanReduced * ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1734364624850000000000 : Int) * 1 * (19686849307830764991301 : Int) = (1734364624850000000000 : Int) * 19686849307830764991301 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F01AtanReduced - ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F01AtanReduced * ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1734364624850000000000) (19686849307830764991301) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G024082F01AtanRatio = N3.frac (1734364624850000000000) (19686849307830764991301) := rfl
  have hInt35 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (19686849307830764991301 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1734364624850000000000 : Int) * 19686849307830764991301 = (1734364624850000000000 : Int) * 19686849307830764991301 := rfl
  have hBridge38 : ((q11EdgeS003G024082F01AtanReduced - ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G024082F01AtanReduced * ((q11EdgeS003G024082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G024082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G024082F01AtanDown_exact : rdn q11EdgeS003G024082F01AtanRatio = q11EdgeS003G024082F01AtanDown := by
  have hBridge1 : q11EdgeS003G024082F01AtanRatio = N3.frac (1734364624850000000000) (19686849307830764991301) := rfl
  have hInt2 : 0 < (19686849307830764991301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (96864360670 : Int) * 19686849307830764991301 ≤ (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16276004394210523468330 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 < ((96864360670 : Int)+1) * 19686849307830764991301 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3410844913620241522970 rfl
  have hBridge5 : (rdn q11EdgeS003G024082F01AtanRatio) = N3.frac (96864360670) 1099511627776 := root129_rdn_cert (96864360670 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96864360670 : Int) * 549755813888 = (48432180335 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G024082F01AtanRatio) = q11EdgeS003G024082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G024082F01AtanUp_exact : rup q11EdgeS003G024082F01AtanRatio = q11EdgeS003G024082F01AtanUp := by
  have hBridge1 : q11EdgeS003G024082F01AtanRatio = N3.frac (1734364624850000000000) (19686849307830764991301) := rfl
  have hInt2 : 0 < (19686849307830764991301 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((96864360671 : Int)-1) * 19686849307830764991301 < (1734364624850000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16276004394210523468329 rfl
  have hInt4 : (1734364624850000000000 : Int) * 1099511627776 ≤ (96864360671 : Int) * 19686849307830764991301 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3410844913620241522971 rfl
  have hBridge5 : (rup q11EdgeS003G024082F01AtanRatio) = N3.frac (96864360671) 1099511627776 := root129_rup_cert (96864360671 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G024082F01AtanUp = N3.frac (96864360671) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (96864360671 : Int) * 1099511627776 = (96864360671 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G024082F01AtanRatio) = q11EdgeS003G024082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G024082F01AtanH0 : Rat := ((22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341 : Rat) / (9 * 2 ^ 390))
def q11EdgeS003G024082F01AtanH1 : Rat := ((24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243 : Rat) / (9 * 2 ^ 312))
def q11EdgeS003G024082F01AtanH2 : Rat := ((247093724787448926084942306142560317076294495813166459306817670104484281 : Rat) / (45 * 2 ^ 234))
def q11EdgeS003G024082F01AtanH3 : Rat := ((817163623891476379120326362335537219637133510749 : Rat) / (63 * 2 ^ 156))
def q11EdgeS003G024082F01AtanH4 : Rat := ((300312265373837507639269 : Rat) / (9 * 2 ^ 78))
def q11EdgeS003G024082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G024082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G024082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G024082F01AtanP1 : Rat := ((2345676092001960712225 : Rat) / (1 * 2 ^ 78))
def q11EdgeS003G024082F01AtanP2 : Rat := ((5502196328589590855578953093792429264450625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS003G024082F01AtanP3 : Rat := ((12906370381473567573599190818296616799006676964628756098346390625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS003G024082F01AtanP4 : Rat := ((30274164438344772865525405430480209710603073434530755594971502718224008570383062890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS003G024082F01AtanP5 : Rat := ((71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS003G024082F01AtanP6 : Rat := ((166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS003G024082F01AtanH6_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 6 0 = q11EdgeS003G024082F01AtanH6 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G024082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G024082F01AtanH5_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 5 1 = q11EdgeS003G024082F01AtanH5 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2345676092001960712225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH6)) = q11EdgeS003G024082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F01AtanDown ^ 2) 5 0 q11EdgeS003G024082F01AtanH6 q11EdgeS003G024082F01AtanH5 q11EdgeS003G024082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_04f6a24484b17a90 : q11EdgeS003G024082F01AtanH4 = N3.frac (300312265373837507639269) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanH4_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 4 2 = q11EdgeS003G024082F01AtanH4 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH4 = N3.frac (300312265373837507639269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04f6a24484b17a90
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2345676092001960712225 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-213243281091087337475 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH5) = N3.frac (-213243281091087337475) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-213243281091087337475 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300312265373837507639269 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH5)) = N3.frac (300312265373837507639269) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300312265373837507639269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300312265373837507639269 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH5)) = q11EdgeS003G024082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F01AtanDown ^ 2) 4 1 q11EdgeS003G024082F01AtanH5 q11EdgeS003G024082F01AtanH4 q11EdgeS003G024082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9c8b494691b2d47e : q11EdgeS003G024082F01AtanH3 = N3.frac (817163623891476379120326362335537219637133510749) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanH3_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 3 3 = q11EdgeS003G024082F01AtanH3 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH3 = N3.frac (817163623891476379120326362335537219637133510749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c8b494691b2d47e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F01AtanH4 = N3.frac (300312265373837507639269) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_04f6a24484b17a90
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2345676092001960712225 : Int) * (300312265373837507639269 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-704435301022358909892336581053139845618363525 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH4) = N3.frac (-704435301022358909892336581053139845618363525) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-704435301022358909892336581053139845618363525 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (817163623891476379120326362335537219637133510749 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH4)) = N3.frac (817163623891476379120326362335537219637133510749) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (817163623891476379120326362335537219637133510749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (817163623891476379120326362335537219637133510749 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH4)) = q11EdgeS003G024082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F01AtanDown ^ 2) 3 2 q11EdgeS003G024082F01AtanH4 q11EdgeS003G024082F01AtanH3 q11EdgeS003G024082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bd34259dffd1e081 : q11EdgeS003G024082F01AtanH2 = N3.frac (247093724787448926084942306142560317076294495813166459306817670104484281) (((45 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanH2_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 2 4 = q11EdgeS003G024082F01AtanH2 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH2 = N3.frac (247093724787448926084942306142560317076294495813166459306817670104484281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd34259dffd1e081
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F01AtanH3 = N3.frac (817163623891476379120326362335537219637133510749) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_9c8b494691b2d47e
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2345676092001960712225 : Int) * (817163623891476379120326362335537219637133510749 : Int) * (((9 * 2 ^ 234 : Nat) : Int) : Int) = (-273828739402274052541780979882519842389085436993491335806640390458075 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH3) = N3.frac (-273828739402274052541780979882519842389085436993491335806640390458075) (((9 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 234 : Nat) : Int) + (-273828739402274052541780979882519842389085436993491335806640390458075 : Int) * 5) * (((45 * 2 ^ 234 : Nat) : Int) : Int) = (247093724787448926084942306142560317076294495813166459306817670104484281 : Int) * 5 * ((9 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH3)) = N3.frac (247093724787448926084942306142560317076294495813166459306817670104484281) (((45 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (247093724787448926084942306142560317076294495813166459306817670104484281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) = (247093724787448926084942306142560317076294495813166459306817670104484281 : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH3)) = q11EdgeS003G024082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F01AtanDown ^ 2) 2 3 q11EdgeS003G024082F01AtanH3 q11EdgeS003G024082F01AtanH2 q11EdgeS003G024082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_318e9c1b1c75551f : q11EdgeS003G024082F01AtanH1 = N3.frac (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243) (((9 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanH1_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 1 5 = q11EdgeS003G024082F01AtanH1 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH1 = N3.frac (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243) (((9 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_318e9c1b1c75551f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F01AtanH2 = N3.frac (247093724787448926084942306142560317076294495813166459306817670104484281) (((45 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_bd34259dffd1e081
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2345676092001960712225 : Int) * (247093724787448926084942306142560317076294495813166459306817670104484281 : Int) * (((9 * 2 ^ 312 : Nat) : Int) : Int) = (-115920368543526241455087173070777269440375349877326005857586837631990952472625946271415407045 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((45 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH2) = N3.frac (-115920368543526241455087173070777269440375349877326005857586837631990952472625946271415407045) (((9 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 312 : Nat) : Int) + (-115920368543526241455087173070777269440375349877326005857586837631990952472625946271415407045 : Int) * 3) * (((9 * 2 ^ 312 : Nat) : Int) : Int) = (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243 : Int) * 3 * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH2)) = N3.frac (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243) (((9 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243 : Int) * ((9 * 2 ^ 312 : Nat) : Int) = (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243 : Int) * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH2)) = q11EdgeS003G024082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F01AtanDown ^ 2) 1 4 q11EdgeS003G024082F01AtanH2 q11EdgeS003G024082F01AtanH1 q11EdgeS003G024082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_c75740a172ba4f40 : q11EdgeS003G024082F01AtanH0 = N3.frac (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341) (((9 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanH0_exact : hsum (-q11EdgeS003G024082F01AtanDown ^ 2) 0 6 = q11EdgeS003G024082F01AtanH0 := by
  have hBridge1 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge8 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (-2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G024082F01AtanH0 = N3.frac (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341) (((9 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c75740a172ba4f40
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G024082F01AtanH1 = N3.frac (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243) (((9 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_318e9c1b1c75551f
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2345676092001960712225 : Int) * (24915177708654638786611573446103661573560068271489698641959307004034646459019255499310171549243 : Int) * (((9 * 2 ^ 390 : Nat) : Int) : Int) = (-58442936679171379180172064161599277985141212298185693291360558947341073249789264248007143911245801730779447939595675 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH1) = N3.frac (-58442936679171379180172064161599277985141212298185693291360558947341073249789264248007143911245801730779447939595675) (((9 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 390 : Nat) : Int) + (-58442936679171379180172064161599277985141212298185693291360558947341073249789264248007143911245801730779447939595675 : Int) * 1) * (((9 * 2 ^ 390 : Nat) : Int) : Int) = (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341 : Int) * 1 * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH1)) = N3.frac (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341) (((9 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341 : Int) * ((9 * 2 ^ 390 : Nat) : Int) = (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341 : Int) * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G024082F01AtanDown ^ 2)) * q11EdgeS003G024082F01AtanH1)) = q11EdgeS003G024082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G024082F01AtanDown ^ 2) 0 5 q11EdgeS003G024082F01AtanH1 q11EdgeS003G024082F01AtanH0 q11EdgeS003G024082F01AtanH1_exact hBridge33
theorem q11EdgeS003G024082F01AtanP0_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G024082F01AtanP0 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G024082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8d8981507ab5cf79 : q11EdgeS003G024082F01AtanP1 = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanP1_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G024082F01AtanP1 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP1 = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d8981507ab5cf79
  have hBridge2 : q11EdgeS003G024082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge10 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2345676092001960712225 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01AtanP0 * (q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2345676092001960712225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (2345676092001960712225 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F01AtanP0 * (q11EdgeS003G024082F01AtanDown ^ 2)) = q11EdgeS003G024082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01AtanDown ^ 2) 0 q11EdgeS003G024082F01AtanP0 q11EdgeS003G024082F01AtanP1 q11EdgeS003G024082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_6060ad05fc73e2d8 : q11EdgeS003G024082F01AtanP2 = N3.frac (5502196328589590855578953093792429264450625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanP2_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G024082F01AtanP2 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP2 = N3.frac (5502196328589590855578953093792429264450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6060ad05fc73e2d8
  have hBridge2 : q11EdgeS003G024082F01AtanP1 = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8d8981507ab5cf79
  have hBridge3 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge10 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2345676092001960712225 : Int) * (2345676092001960712225 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (5502196328589590855578953093792429264450625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01AtanP1 * (q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (5502196328589590855578953093792429264450625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5502196328589590855578953093792429264450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (5502196328589590855578953093792429264450625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F01AtanP1 * (q11EdgeS003G024082F01AtanDown ^ 2)) = q11EdgeS003G024082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01AtanDown ^ 2) 1 q11EdgeS003G024082F01AtanP1 q11EdgeS003G024082F01AtanP2 q11EdgeS003G024082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c736fdb5b5efe7d7 : q11EdgeS003G024082F01AtanP3 = N3.frac (12906370381473567573599190818296616799006676964628756098346390625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanP3_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G024082F01AtanP3 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP3 = N3.frac (12906370381473567573599190818296616799006676964628756098346390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c736fdb5b5efe7d7
  have hBridge2 : q11EdgeS003G024082F01AtanP2 = N3.frac (5502196328589590855578953093792429264450625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6060ad05fc73e2d8
  have hBridge3 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge10 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5502196328589590855578953093792429264450625 : Int) * (2345676092001960712225 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (12906370381473567573599190818296616799006676964628756098346390625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01AtanP2 * (q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (12906370381473567573599190818296616799006676964628756098346390625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12906370381473567573599190818296616799006676964628756098346390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (12906370381473567573599190818296616799006676964628756098346390625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F01AtanP2 * (q11EdgeS003G024082F01AtanDown ^ 2)) = q11EdgeS003G024082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01AtanDown ^ 2) 2 q11EdgeS003G024082F01AtanP2 q11EdgeS003G024082F01AtanP3 q11EdgeS003G024082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_37046079f97420aa : q11EdgeS003G024082F01AtanP4 = N3.frac (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanP4_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G024082F01AtanP4 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP4 = N3.frac (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_37046079f97420aa
  have hBridge2 : q11EdgeS003G024082F01AtanP3 = N3.frac (12906370381473567573599190818296616799006676964628756098346390625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c736fdb5b5efe7d7
  have hBridge3 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge10 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12906370381473567573599190818296616799006676964628756098346390625 : Int) * (2345676092001960712225 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01AtanP3 * (q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F01AtanP3 * (q11EdgeS003G024082F01AtanDown ^ 2)) = q11EdgeS003G024082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01AtanDown ^ 2) 3 q11EdgeS003G024082F01AtanP3 q11EdgeS003G024082F01AtanP4 q11EdgeS003G024082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_c63749a2127d8616 : q11EdgeS003G024082F01AtanP5 = N3.frac (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanP5_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G024082F01AtanP5 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP5 = N3.frac (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c63749a2127d8616
  have hBridge2 : q11EdgeS003G024082F01AtanP4 = N3.frac (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_37046079f97420aa
  have hBridge3 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge10 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30274164438344772865525405430480209710603073434530755594971502718224008570383062890625 : Int) * (2345676092001960712225 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01AtanP4 * (q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F01AtanP4 * (q11EdgeS003G024082F01AtanDown ^ 2)) = q11EdgeS003G024082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01AtanDown ^ 2) 4 q11EdgeS003G024082F01AtanP4 q11EdgeS003G024082F01AtanP5 q11EdgeS003G024082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8d219d61f2cc690b : q11EdgeS003G024082F01AtanP6 = N3.frac (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanP6_exact : (q11EdgeS003G024082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G024082F01AtanP6 := by
  have hBridge1 : q11EdgeS003G024082F01AtanP6 = N3.frac (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d219d61f2cc690b
  have hBridge2 : q11EdgeS003G024082F01AtanP5 = N3.frac (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c63749a2127d8616
  have hBridge3 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (48432180335 : Int) * (48432180335 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (2345676092001960712225 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G024082F01AtanDown ^ 2) = (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanDown) := pow_two q11EdgeS003G024082F01AtanDown
  have hBridge10 : (q11EdgeS003G024082F01AtanDown ^ 2) = N3.frac (2345676092001960712225) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (71013383728361300688149197391806679940783492191899263796025546537084617377856892448163928281842592275390625 : Int) * (2345676092001960712225 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G024082F01AtanP5 * (q11EdgeS003G024082F01AtanDown ^ 2)) = N3.frac (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G024082F01AtanP5 * (q11EdgeS003G024082F01AtanDown ^ 2)) = q11EdgeS003G024082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G024082F01AtanDown ^ 2) 5 q11EdgeS003G024082F01AtanP5 q11EdgeS003G024082F01AtanP6 q11EdgeS003G024082F01AtanP5_exact hBridge19
def q11EdgeS003G024082F01AtanSeries : QI := ⟨((4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Rat) / (117 * 2 ^ 507)), ((4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Rat) / (117 * 2 ^ 507))⟩
def q11EdgeS003G024082F01AtanShifted : QI := ⟨((4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Rat) / (117 * 2 ^ 507)), ((4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Rat) / (117 * 2 ^ 507))⟩
def q11EdgeS003G024082F01AtanPositive : QI := ⟨((6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873 : Rat) / (11157989501953125 * 2 ^ 507)), ((6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511 : Rat) / (11157989501953125 * 2 ^ 507))⟩
def q11EdgeS003G024082F01AtanValue : QI := ⟨((1630493899265 : Rat) / 1099511627776), ((1630493899267 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_f88ceda5b2353af0 : q11EdgeS003G024082F01AtanSeries.lo = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b8b0e126de25c8ff : q11EdgeS003G024082F01AtanSeries.hi = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanSeries_exact : atser q11EdgeS003G024082F01AtanRatio = q11EdgeS003G024082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G024082F01AtanRatio q11EdgeS003G024082F01AtanDown q11EdgeS003G024082F01AtanUp q11EdgeS003G024082F01AtanH0 q11EdgeS003G024082F01AtanP6 q11EdgeS003G024082F01AtanSeries
    q11EdgeS003G024082F01AtanDown_exact q11EdgeS003G024082F01AtanUp_exact q11EdgeS003G024082F01AtanH0_exact q11EdgeS003G024082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01AtanDown = N3.frac (48432180335) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G024082F01AtanUp = N3.frac (96864360671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G024082F01AtanH0 = N3.frac (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341) (((9 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_c75740a172ba4f40
  have hBridge7 : q11EdgeS003G024082F01AtanP6 = N3.frac (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_8d219d61f2cc690b
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (48432180335 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 48432180335 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G024082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((9 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt14 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt15 : (48432180335 : Int) * (22637112632444048647092555033521122273740788607489911587446856441898194667132604047926610218902465607373838274477130341 : Int) * (((9 * 2 ^ 429 : Nat) : Int) : Int) = (1096364721278236735873499398819406963993399108883064929696432273422869813829501576607332568967138040072465041070601604508612044235 : Int) * 549755813888 * ((9 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanH0) = N3.frac (1096364721278236735873499398819406963993399108883064929696432273422869813829501576607332568967138040072465041070601604508612044235) (((9 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (48432180335 : Int) * (166574396423778162171829534132425840866941866855003335627957138065766145559714211038225687320844431600673901039637548965087890625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) = N3.frac (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) / (13 : Rat)) = N3.frac (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : ((1096364721278236735873499398819406963993399108883064929696432273422869813829501576607332568967138040072465041070601604508612044235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375 : Int) * ((9 * 2 ^ 429 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * ((9 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanH0) - ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) / (13 : Rat))) = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((9 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt37 : ((1096364721278236735873499398819406963993399108883064929696432273422869813829501576607332568967138040072465041070601604508612044235 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (8067561206790203032340923253980686095881741235483080848159750578451679051685938180065594066752460515764411082679669754514529337874755859375 : Int) * ((9 * 2 ^ 429 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (4307626762620607262026751468766245388518099507107797178940233797873855483502363401038093911977882537535691289845496567748697109742638021750561048031744295 : Int) * ((9 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanH0) + ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) / (13 : Rat))) = N3.frac (4307626762620607262026751468766245388518099507107797178940233797873855483502363401038093911977882537535691289845496567748697109742638021750561048031744295) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((96864360671 : Int) * 549755813888 - (48432180335 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS003G024082F01AtanUp - q11EdgeS003G024082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt47 : ((4307626762620607262026751468766245388518099507107797178940233797873855483502363401038093911977882537535691289845496567748697109742638021750561048031744295 : Int) * 1099511627776 + (1 : Int) * ((117 * 2 ^ 507 : Nat) : Int)) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * ((117 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanH0) + ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F01AtanUp - q11EdgeS003G024082F01AtanDown)) = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G024082F01AtanSeries.lo = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f88ceda5b2353af0
  have hBridge52 : q11EdgeS003G024082F01AtanSeries.hi = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8b0e126de25c8ff
  have hInt53 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt54 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt55 : (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanH0) - ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) / (13 : Rat))) = q11EdgeS003G024082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt58 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt59 : (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanH0) + ((q11EdgeS003G024082F01AtanDown * q11EdgeS003G024082F01AtanP6) / (13 : Rat))) + (q11EdgeS003G024082F01AtanUp - q11EdgeS003G024082F01AtanDown)) = q11EdgeS003G024082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_1c13bd3bc9491ab4 : q11EdgeS003G024082F01AtanShifted.lo = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5e07531cb4e17620 : q11EdgeS003G024082F01AtanShifted.hi = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanShifted_exact : atanS q11EdgeS003G024082F01AtanReduced = q11EdgeS003G024082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G024082F01AtanReduced q11EdgeS003G024082F01AtanRatio q11EdgeS003G024082F01AtanIndex q11EdgeS003G024082F01AtanSeries q11EdgeS003G024082F01AtanShifted
    q11EdgeS003G024082F01AtanIndex_exact q11EdgeS003G024082F01AtanRatio_exact q11EdgeS003G024082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01AtanSeries.lo = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f88ceda5b2353af0
  have hBridge5 : q11EdgeS003G024082F01AtanSeries.hi = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b8b0e126de25c8ff
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt8 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt9 : ((0 : Int) * ((117 * 2 ^ 507 : Nat) : Int) + (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * 1) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * 1 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G024082F01AtanSeries.lo) = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt13 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt14 : ((0 : Int) * ((117 * 2 ^ 507 : Nat) : Int) + (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * 1) * (((117 * 2 ^ 507 : Nat) : Int) : Int) = (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * 1 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G024082F01AtanSeries.hi) = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G024082F01AtanShifted.lo = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c13bd3bc9491ab4
  have hBridge17 : q11EdgeS003G024082F01AtanShifted.hi = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e07531cb4e17620
  have hInt18 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt19 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt20 : (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G024082F01AtanSeries.lo) = q11EdgeS003G024082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt23 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt24 : (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * ((117 * 2 ^ 507 : Nat) : Int) = (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G024082F01AtanSeries.hi) = q11EdgeS003G024082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G024082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3a464d064b6ec156 : q11EdgeS003G024082F01AtanPositive.lo = N3.frac (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d367699026e12e54 : q11EdgeS003G024082F01AtanPositive.hi = N3.frac (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS003G024082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G024082F01AtanPositive_exact : atanP q11EdgeS003G024082F01AtanMagnitude = q11EdgeS003G024082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G024082F01AtanMagnitude q11EdgeS003G024082F01AtanReduced q11EdgeS003G024082F01AtanShifted q11EdgeS003G024082F01AtanPositive
    q11EdgeS003G024082F01AtanReduced_exact q11EdgeS003G024082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01AtanMagnitude = N3.frac (19686849307830764991301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (1 : Int) * 1734364624850000000000 < (19686849307830764991301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17952484682980764991300 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G024082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G024082F01AtanShifted.lo = N3.frac (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_1c13bd3bc9491ab4
  have hBridge24 : q11EdgeS003G024082F01AtanShifted.hi = N3.frac (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871) (((117 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5e07531cb4e17620
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt32 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt33 : ((157079632679489661923 : Int) * ((117 * 2 ^ 507 : Nat) : Int) - (4307626762665192782093520400781827282547127883300739803780541613382952329727481625335202380917589057806495557500000931877262121324518809489144633161240871 : Int) * 100000000000000000000) * (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) = (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873 : Int) * 100000000000000000000 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F01AtanShifted.hi) = N3.frac (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((117 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 117 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 116)
  have hInt42 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt43 : ((314159265358979323847 : Int) * ((117 * 2 ^ 507 : Nat) : Int) - (4307626762620462045925029245111663251899527854758071307597995102418588607991951270815163565090641356842489745556212808349208875687056760222479302426275545 : Int) * 200000000000000000000) * (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) = (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511 : Int) * 200000000000000000000 * ((117 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F01AtanShifted.lo) = N3.frac (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G024082F01AtanPositive.lo = N3.frac (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a464d064b6ec156
  have hBridge46 : q11EdgeS003G024082F01AtanPositive.hi = N3.frac (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d367699026e12e54
  have hInt47 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt48 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt49 : (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) = (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G024082F01AtanShifted.hi) = q11EdgeS003G024082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt52 : (((11157989501953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt53 : (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) = (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G024082F01AtanShifted.lo) = q11EdgeS003G024082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G024082F01AtanValue_exact : atanI q11EdgeS003G024082F01AtanArgument = q11EdgeS003G024082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G024082F01AtanArgument q11EdgeS003G024082F01AtanMagnitude q11EdgeS003G024082F01AtanPositive q11EdgeS003G024082F01AtanValue
    q11EdgeS003G024082F01AtanMagnitude_exact q11EdgeS003G024082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01AtanArgument = N3.frac (19686849307830764991301) (1734364624850000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1734364624850000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1734364624849999999999 rfl
  have hInt7 : (0 : Int) * 1734364624850000000000 ≤ (19686849307830764991301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19686849307830764991301 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G024082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G024082F01AtanPositive.lo = N3.frac (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3a464d064b6ec156
  have hBridge10 : q11EdgeS003G024082F01AtanPositive.hi = N3.frac (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511) (((11157989501953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_d367699026e12e54
  have hInt11 : 0 < ((11157989501953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt12 : (1630493899265 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) ≤ (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 28567894448105719264696972076519589720360821893504838565774368764672041697249505107027037356863833041611465923659073699167941804254152013766137645495918729886536040448 rfl
  have hInt13 : (6932870718424248843814650322398075876877284301847502762841770334860198110211691346003783262278218460738800234024184487596077728043226103465036205035506754582556364692873 : Int) * 1099511627776 < ((1630493899265 : Int)+1) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4646562734505124246452383039261726269768739756561555956960899093970284674359231487585143382591021742967345346123759484749054946573047984060934029932104081270113463959551 rfl
  have hBridge14 : (rdn q11EdgeS003G024082F01AtanPositive.lo) = N3.frac (1630493899265) 1099511627776 := root129_rdn_cert (1630493899265 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((11157989501953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 11157989501953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 11157989501953124)
  have hInt16 : ((1630493899267 : Int)-1) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) < (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43794932057856397876411593664295074907712554206198834872501747058134218951864325511432125159177378146098049366433914855389963102223323084705252079773080651821310017535 rfl
  have hInt17 : (6932870718428514699261809388063266300258535415075453728789925610908101973467386613887377519108598874903692914808138328501792873206279019742333751317809727779714533499511 : Int) * 1099511627776 ≤ (1630493899267 : Int) * ((11157989501953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4631335696895373567840668417673950784581388024248861960654171715676822497104616667180738294788708197862858762680984643592832925275078812989994915497826919348178689982464 rfl
  have hBridge18 : (rup q11EdgeS003G024082F01AtanPositive.hi) = N3.frac (1630493899267) 1099511627776 := root129_rup_cert (1630493899267 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G024082F01AtanValue.lo = N3.frac (1630493899265) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G024082F01AtanValue.hi = N3.frac (1630493899267) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1630493899265 : Int) * 1099511627776 = (1630493899265 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G024082F01AtanPositive.lo) = q11EdgeS003G024082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1630493899267 : Int) * 1099511627776 = (1630493899267 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G024082F01AtanPositive.hi) = q11EdgeS003G024082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G024082F01 : EV := ⟨⟨((2041285937673 : Rat) / 1099511627776), ((2041285937679 : Rat) / 1099511627776)⟩, ⟨((743101517231 : Rat) / 549755813888), ((1486203034463 : Rat) / 1099511627776)⟩, ⟨((1630493899265 : Rat) / 1099511627776), ((1630493899267 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G024082F01AtU_exact : edge q11EdgeS003G024082F01U q11EdgeS003G024082Y = q11EdgeS003G024082F01 := by
  refine q11Edge082_exact q11EdgeS003G024082F01U q11EdgeS003G024082Y q11EdgeS003G024082F01LogArgument q11EdgeS003G024082F01AtanArgument q11EdgeS003G024082F01LogValue q11EdgeS003G024082F01AtanValue q11EdgeS003G024082F01
    q11EdgeS003G024082F01LogArgument_exact q11EdgeS003G024082F01AtanArgument_exact q11EdgeS003G024082F01LogValue_exact q11EdgeS003G024082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G024082F01U = N3.frac (19686849307830764991301) (5114720186568947245000) := rfl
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
  have hInt18 : (0 : Int) * 5114720186568947245000 ≤ (19686849307830764991301 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19686849307830764991301 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G024082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1022944037313789449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1022944037313789448 rfl
  have hInt22 : (0 : Int) * 1022944037313789449 ≤ (346872924970000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 346872924970000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G024082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G024082F01LogValue.lo = N3.frac (743101517231) (274877906944) := rfl
  have hBridge25 : q11EdgeS003G024082F01LogValue.hi = N3.frac (1486203034463) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (743101517231 : Int) * (549755813888 : Int) = (743101517231 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) = N3.frac (743101517231) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1486203034463 : Int) * (1099511627776 : Int) = (1486203034463 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) = N3.frac (1486203034463) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G024082F01AtanValue.lo = N3.frac (1630493899265) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G024082F01AtanValue.hi = N3.frac (1630493899267) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((743101517231 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (193345703343 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) - (1 : Rat)) = N3.frac (193345703343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (19686849307830764991301 : Int) * (193345703343 : Int) * (2811847158976594798902310338560000 : Int) = (3806367726030191974856833121619243 : Int) * 5114720186568947245000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) - (1 : Rat))) = N3.frac (3806367726030191974856833121619243) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (346872924970000000 : Int) * (1630493899265 : Int) * (8787022371801858746569719808 : Int) = (4418548343623367837086328125 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.lo) = N3.frac (4418548343623367837086328125) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2811847158976594798902310338560000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3806367726030191974856833121619243 : Int) * 8787022371801858746569719808 + (4418548343623367837086328125 : Int) * 2811847158976594798902310338560000) * (2811847158976594798902310338560000 : Int) = (5220303195989669682724458121619243 : Int) * 2811847158976594798902310338560000 * 8787022371801858746569719808 := rfl
  have hBridge57 : ((q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.lo)) = N3.frac (5220303195989669682724458121619243) (2811847158976594798902310338560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1486203034463 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (386691406687 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) - (1 : Rat)) = N3.frac (386691406687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5114720186568947245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (19686849307830764991301 : Int) * (386691406687 : Int) * (5623694317953189597804620677120000 : Int) = (7612735452080070799021497008229787 : Int) * 5114720186568947245000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) - (1 : Rat))) = N3.frac (7612735452080070799021497008229787) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1022944037313789449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (346872924970000000 : Int) * (1630493899267 : Int) * (8787022371801858746569719808 : Int) = (4418548343628787726538984375 : Int) * 1022944037313789449 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.hi) = N3.frac (4418548343628787726538984375) (8787022371801858746569719808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8787022371801858746569719808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5623694317953189597804620677120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((7612735452080070799021497008229787 : Int) * 8787022371801858746569719808 + (4418548343628787726538984375 : Int) * 5623694317953189597804620677120000) * (5623694317953189597804620677120000 : Int) = (10440606392002494944006447008229787 : Int) * 5623694317953189597804620677120000 * 8787022371801858746569719808 := rfl
  have hBridge77 : ((q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.hi)) = N3.frac (10440606392002494944006447008229787) (5623694317953189597804620677120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2811847158976594798902310338560000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2041285937673 : Int) * 2811847158976594798902310338560000 ≤ (5220303195989669682724458121619243 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2157454995048985215625559244013568 rfl
  have hInt80 : (5220303195989669682724458121619243 : Int) * 1099511627776 < ((2041285937673 : Int)+1) * 2811847158976594798902310338560000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 654392163927609583276751094546431 rfl
  have hBridge81 : (rdn ((q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.lo))) = N3.frac (2041285937673) 1099511627776 := root129_rdn_cert (2041285937673 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5623694317953189597804620677120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2041285937679 : Int)-1) * 5623694317953189597804620677120000 < (10440606392002494944006447008229787 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1656266272217715921011892092403711 rfl
  have hInt84 : (10440606392002494944006447008229787 : Int) * 1099511627776 ≤ (2041285937679 : Int) * 5623694317953189597804620677120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3967428045735473676792728584716288 rfl
  have hBridge85 : (rup ((q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.hi))) = N3.frac (2041285937679) 1099511627776 := root129_rup_cert (2041285937679 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G024082F01.g.lo = N3.frac (2041285937673) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2041285937673 : Int) * 1099511627776 = (2041285937673 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.lo))) = q11EdgeS003G024082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G024082F01.g.hi = N3.frac (2041285937679) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2041285937679 : Int) * 1099511627776 = (2041285937679 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G024082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G024082Y * q11EdgeS003G024082F01AtanValue.hi))) = q11EdgeS003G024082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G024082F01.l.lo = N3.frac (743101517231) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (743101517231 : Int) * 549755813888 = (743101517231 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.lo) = q11EdgeS003G024082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G024082F01.l.hi = N3.frac (1486203034463) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1486203034463 : Int) * 1099511627776 = (1486203034463 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G024082F01LogValue.hi) = q11EdgeS003G024082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G024082F01.a.lo = N3.frac (1630493899265) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1630493899265 : Int) * 1099511627776 = (1630493899265 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G024082F01AtanValue.lo = q11EdgeS003G024082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G024082F01.a.hi = N3.frac (1630493899267) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1630493899267 : Int) * 1099511627776 = (1630493899267 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G024082F01AtanValue.hi = q11EdgeS003G024082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G024082F01_exact : edge (q11EdgeS003G024082X + frequencyEdge 1) q11EdgeS003G024082Y = q11EdgeS003G024082F01 := by
  rw [q11EdgeS003G024082F01U_exact]
  exact q11EdgeS003G024082F01AtU_exact

end Li2Lean.P0.Q11Data
end
