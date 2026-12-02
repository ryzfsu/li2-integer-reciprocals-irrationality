/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G019.Coordinates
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
def q11EdgeS000G019082E2U : Rat := ((126849671016394649801 : Rat) / 312569913953867245000)
def q11EdgeS000G019082E2LogArgument : Rat := ((16205412713678558962259165484097429339601 : Rat) / 97699951109127973476262091083890025000000)
def q11EdgeS000G019082E2AtanArgument : Rat := ((126849671016394649801 : Rat) / 10703909412500000000)
theorem q11EdgeS000G019082E2U_exact : q11EdgeS000G019082X - 2 = q11EdgeS000G019082E2U := by
  have hBridge1 : q11EdgeS000G019082X = N3.frac (751989498924129139801) (312569913953867245000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751989498924129139801 : Int) * 1 - (2 : Int) * 312569913953867245000) * (312569913953867245000 : Int) = (126849671016394649801 : Int) * 312569913953867245000 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082X - (2 : Rat)) = N3.frac (126849671016394649801) (312569913953867245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G019082E2U = N3.frac (126849671016394649801) (312569913953867245000) := rfl
  have hInt9 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (126849671016394649801 : Int) * 312569913953867245000 = (126849671016394649801 : Int) * 312569913953867245000 := rfl
  have hBridge12 : (q11EdgeS000G019082X - (2 : Rat)) = q11EdgeS000G019082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G019082E2LogArgument_exact : q11EdgeS000G019082E2U ^ 2 + q11EdgeS000G019082Y ^ 2 = q11EdgeS000G019082E2LogArgument := by
  have hBridge1 : q11EdgeS000G019082E2U = N3.frac (126849671016394649801) (312569913953867245000) := rfl
  have hInt2 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (126849671016394649801 : Int) * (126849671016394649801 : Int) * (97699951109127973476262091083890025000000 : Int) = (16090839036967552867102915484097429339601 : Int) * 312569913953867245000 * 312569913953867245000 := rfl
  have hBridge6 : (q11EdgeS000G019082E2U * q11EdgeS000G019082E2U) = N3.frac (16090839036967552867102915484097429339601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2U ^ 2) = (q11EdgeS000G019082E2U * q11EdgeS000G019082E2U) := pow_two q11EdgeS000G019082E2U
  have hBridge8 : (q11EdgeS000G019082E2U ^ 2) = N3.frac (16090839036967552867102915484097429339601) (97699951109127973476262091083890025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt10 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2140781882500000 : Int) * (2140781882500000 : Int) * (3907998044365118939050483643355601 : Int) = (4582947068440243806250000000000 : Int) * 62513982790773449 * 62513982790773449 := rfl
  have hBridge14 : (q11EdgeS000G019082Y * q11EdgeS000G019082Y) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G019082Y ^ 2) = (q11EdgeS000G019082Y * q11EdgeS000G019082Y) := pow_two q11EdgeS000G019082Y
  have hBridge16 : (q11EdgeS000G019082Y ^ 2) = N3.frac (4582947068440243806250000000000) (3907998044365118939050483643355601) := hBridge15.trans hBridge14
  have hInt17 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3907998044365118939050483643355601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((16090839036967552867102915484097429339601 : Int) * 3907998044365118939050483643355601 + (4582947068440243806250000000000 : Int) * 97699951109127973476262091083890025000000) * (97699951109127973476262091083890025000000 : Int) = (16205412713678558962259165484097429339601 : Int) * 97699951109127973476262091083890025000000 * 3907998044365118939050483643355601 := rfl
  have hBridge21 : ((q11EdgeS000G019082E2U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = N3.frac (16205412713678558962259165484097429339601) (97699951109127973476262091083890025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G019082E2LogArgument = N3.frac (16205412713678558962259165484097429339601) (97699951109127973476262091083890025000000) := rfl
  have hInt23 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (16205412713678558962259165484097429339601 : Int) * 97699951109127973476262091083890025000000 = (16205412713678558962259165484097429339601 : Int) * 97699951109127973476262091083890025000000 := rfl
  have hBridge26 : ((q11EdgeS000G019082E2U ^ 2) + (q11EdgeS000G019082Y ^ 2)) = q11EdgeS000G019082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G019082E2AtanArgument_exact : q11EdgeS000G019082E2U / q11EdgeS000G019082Y = q11EdgeS000G019082E2AtanArgument := by
  have hBridge1 : q11EdgeS000G019082E2U = N3.frac (126849671016394649801) (312569913953867245000) := rfl
  have hBridge2 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
  have hInt3 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2140781882500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (126849671016394649801 : Int) * 62513982790773449 * (10703909412500000000 : Int) = (126849671016394649801 : Int) * 312569913953867245000 * (2140781882500000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G019082E2U / q11EdgeS000G019082Y) = N3.frac (126849671016394649801) (10703909412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G019082E2AtanArgument = N3.frac (126849671016394649801) (10703909412500000000) := rfl
  have hInt10 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (126849671016394649801 : Int) * 10703909412500000000 = (126849671016394649801 : Int) * 10703909412500000000 := rfl
  have hBridge13 : (q11EdgeS000G019082E2U / q11EdgeS000G019082Y) = q11EdgeS000G019082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G019082E2LogK : Int := -3
def q11EdgeS000G019082E2LogDown : Rat := ((1459000911203 : Rat) / 1099511627776)
def q11EdgeS000G019082E2LogUp : Rat := ((364750227801 : Rat) / 274877906944)
def q11EdgeS000G019082E2LogY : Rat := ((359489283427 : Rat) / 2558512538979)
theorem q11EdgeS000G019082E2LogK_exact : logRed q11EdgeS000G019082E2LogArgument = q11EdgeS000G019082E2LogK := by
  have hBridge1 : q11EdgeS000G019082E2LogArgument = N3.frac (16205412713678558962259165484097429339601) (97699951109127973476262091083890025000000) := rfl
  have hInt2 : (97699951109127973476262091083890025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-9484033880862216952060303607824987179599 : Int) * 16205412713678558962259165484097429339601 + (1573109110957615166548670231508293923286 : Int) * 97699951109127973476262091083890025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G019082E2LogArgument.num = (16205412713678558962259165484097429339601 : Int) ∧ q11EdgeS000G019082E2LogArgument.den = (97699951109127973476262091083890025000000 : Nat) := N3.canonical hInt2 (-9484033880862216952060303607824987179599) (1573109110957615166548670231508293923286) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 16205412713678558962259165484097429339601 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (16205412713678558962259165484097429339601 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 16205412713678558962259165484097429339601 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 97699951109127973476262091083890025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (97699951109127973476262091083890025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 97699951109127973476262091083890025000000 = 136 := N3.log2 hInt8 hInt9
  have hInt11 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt12 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge13 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge13]
  have hBridge16 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge15
  have hBridge17 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge16.trans hBridge14
  have hInt18 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12212493888640996684532761385486253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16205412713678558962259165484097429339601 : Int) * 8 * (12212493888640996684532761385486253125000 : Int) = (16205412713678558962259165484097429339601 : Int) * 97699951109127973476262091083890025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G019082E2LogArgument / pow2z (-3 : Int)) = N3.frac (16205412713678558962259165484097429339601) (12212493888640996684532761385486253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt40 : 0 < (12212493888640996684532761385486253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12212493888640996684532761385486253124999 rfl
  have hInt41 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt42 : (16205412713678558962259165484097429339601 : Int) * 3 ≤ (4 : Int) * 12212493888640996684532761385486253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233737413528309851353549089652724481197 rfl
  have hBridge43 : (q11EdgeS000G019082E2LogArgument / pow2z (-3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge23, hBridge31] using N3.le hInt40 hInt41 hInt42
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : 0 < (12212493888640996684532761385486253125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12212493888640996684532761385486253124999 rfl
  have hInt46 : (2 : Int) * 12212493888640996684532761385486253125000 ≤ (16205412713678558962259165484097429339601 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24191250363753683517711973681319781768803 rfl
  have hBridge47 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G019082E2LogArgument / pow2z (-3 : Int)) := by simpa only [hBridge39, hBridge23] using N3.le hInt44 hInt45 hInt46
  have hInt48 : (133 : Int) - 136 = -3 := rfl
  have he : (Nat.log2 q11EdgeS000G019082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G019082E2LogArgument.den : Int) = -3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 16205412713678558962259165484097429339601 : Int) - (Nat.log2 97699951109127973476262091083890025000000 : Int)) = -3
    rw [hBridge7, hBridge10]
    exact hInt48
  exact root129_logRed_middle q11EdgeS000G019082E2LogArgument (-3) he hBridge43 hBridge47
theorem q11EdgeS000G019082E2LogDown_exact : rdn (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK) = q11EdgeS000G019082E2LogDown := by
  have hInt1 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt2 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge3 : ((2 : Rat) ^ 3) = 8 := by exact_mod_cast hInt2
  have hBridge4 : ((1 : Rat) / 8) = N3.frac (1) (8) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : pow2z (-3 : Int) = ((1 : Rat) / 8) := by rw [root129_pow2z_neg _ hInt1]; change 1 / (2 : Rat) ^ 3 = ((1 : Rat) / 8); rw [hBridge3]
  have hBridge6 : pow2z (-3 : Int) = ((1 : Rat) / 8) := hBridge5
  have hBridge7 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge6.trans hBridge4
  have hBridge8 : pow2z q11EdgeS000G019082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G019082E2LogK]
  have hBridge9 : pow2z q11EdgeS000G019082E2LogK = N3.frac (1) (8) := hBridge8.trans hBridge7
  have hBridge10 : q11EdgeS000G019082E2LogArgument = N3.frac (16205412713678558962259165484097429339601) (97699951109127973476262091083890025000000) := rfl
  have hInt11 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12212493888640996684532761385486253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (16205412713678558962259165484097429339601 : Int) * 8 * (12212493888640996684532761385486253125000 : Int) = (16205412713678558962259165484097429339601 : Int) * 97699951109127973476262091083890025000000 * (1 : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK) = N3.frac (16205412713678558962259165484097429339601) (12212493888640996684532761385486253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge9).trans (N3.div hInt11 hInt14 hInt12 hInt13 hInt15)
  have hInt17 : 0 < (12212493888640996684532761385486253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt18 : (1459000911203 : Int) * 12212493888640996684532761385486253125000 ≤ (16205412713678558962259165484097429339601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10314811348167594065103526756529948982376 rfl
  have hInt19 : (16205412713678558962259165484097429339601 : Int) * 1099511627776 < ((1459000911203 : Int)+1) * 12212493888640996684532761385486253125000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1897682540473402619429234628956304142623 rfl
  have hBridge20 : (rdn (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK)) = N3.frac (1459000911203) 1099511627776 := root129_rdn_cert (1459000911203 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS000G019082E2LogDown = N3.frac (1459000911203) (1099511627776) := rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1459000911203 : Int) * 1099511627776 = (1459000911203 : Int) * 1099511627776 := rfl
  have hBridge25 : (rdn (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK)) = q11EdgeS000G019082E2LogDown := by simpa only [hBridge20, hBridge21] using N3.eq hInt22 hInt23 hInt24
  exact hBridge25
theorem q11EdgeS000G019082E2LogUp_exact : rup (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK) = q11EdgeS000G019082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge2 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge8 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hInt9 : (-3 : Int) < 0 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt10 : (-(-3 : Int)).toNat = 3 := by decide +kernel
  have hInt11 : (2 : Nat) ^ 3 = 8 := rfl
  have hBridge12 : (2 : Rat) ^ 3 = 8 := by exact_mod_cast hInt11
  have hBridge13 : pow2z (-3 : Int) = ((1 : Rat) / (8 : Rat)) := by rw [root129_pow2z_neg _ hInt9, hInt10, hBridge12]
  have hBridge14 : pow2z (-3 : Int) = N3.frac (1) (8) := hBridge13.trans hBridge8
  have hBridge15 : pow2z q11EdgeS000G019082E2LogK = pow2z (-3 : Int) := by simp only [q11EdgeS000G019082E2LogK]
  have hBridge16 : pow2z q11EdgeS000G019082E2LogK = N3.frac (1) (8) := hBridge15.trans hBridge14
  have hBridge17 : q11EdgeS000G019082E2LogArgument = N3.frac (16205412713678558962259165484097429339601) (97699951109127973476262091083890025000000) := rfl
  have hInt18 : (97699951109127973476262091083890025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (12212493888640996684532761385486253125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (16205412713678558962259165484097429339601 : Int) * 8 * (12212493888640996684532761385486253125000 : Int) = (16205412713678558962259165484097429339601 : Int) * 97699951109127973476262091083890025000000 * (1 : Int) := rfl
  have hBridge23 : (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK) = N3.frac (16205412713678558962259165484097429339601) (12212493888640996684532761385486253125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge17 hBridge16).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hInt24 : 0 < (12212493888640996684532761385486253125000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt25 : ((1459000911204 : Int)-1) * 12212493888640996684532761385486253125000 < (16205412713678558962259165484097429339601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10314811348167594065103526756529948982375 rfl
  have hInt26 : (16205412713678558962259165484097429339601 : Int) * 1099511627776 ≤ (1459000911204 : Int) * 12212493888640996684532761385486253125000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1897682540473402619429234628956304142624 rfl
  have hBridge27 : (rup (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK)) = N3.frac (1459000911204) 1099511627776 := root129_rup_cert (1459000911204 : Int) hInt24 hBridge23 hInt25 hInt26
  have hBridge28 : q11EdgeS000G019082E2LogUp = N3.frac (364750227801) (274877906944) := rfl
  have hInt29 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1459000911204 : Int) * 274877906944 = (364750227801 : Int) * 1099511627776 := rfl
  have hBridge32 : (rup (q11EdgeS000G019082E2LogArgument / pow2z q11EdgeS000G019082E2LogK)) = q11EdgeS000G019082E2LogUp := by simpa only [hBridge27, hBridge28] using N3.eq hInt29 hInt30 hInt31
  exact hBridge32
theorem q11EdgeS000G019082E2LogY_exact : logCoordinate q11EdgeS000G019082E2LogDown = q11EdgeS000G019082E2LogY := by
  have hBridge1 : q11EdgeS000G019082E2LogDown = N3.frac (1459000911203) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1459000911203 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (359489283427 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G019082E2LogDown - (1 : Rat)) = N3.frac (359489283427) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1459000911203 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2558512538979 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G019082E2LogDown + (1 : Rat)) = N3.frac (2558512538979) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (359489283427 : Int) * 1099511627776 * (2558512538979 : Int) = (359489283427 : Int) * 1099511627776 * (2558512538979 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G019082E2LogDown - (1 : Rat)) / (q11EdgeS000G019082E2LogDown + (1 : Rat))) = N3.frac (359489283427) (2558512538979) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G019082E2LogDown = ((q11EdgeS000G019082E2LogDown - (1 : Rat)) / (q11EdgeS000G019082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G019082E2LogDown = N3.frac (359489283427) (2558512538979) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt23 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (359489283427 : Int) * 2558512538979 = (359489283427 : Int) * 2558512538979 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G019082E2LogDown = q11EdgeS000G019082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G019082E2LogH0 : Rat := ((1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804 : Rat) / 1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795)
def q11EdgeS000G019082E2LogH1 : Rat := ((79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921 : Rat) / 235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995)
def q11EdgeS000G019082E2LogH2 : Rat := ((7302481415579623455694533797940924372999982656252285299967366168982985432864 : Rat) / 35996872785205851011091032304496324712811078787764377462935023299155253622195)
def q11EdgeS000G019082E2LogH3 : Rat := ((159567945704618615490017050804712378706647796370765 : Rat) / 1099815078094168393742287159692751106417695167947679)
def q11EdgeS000G019082E2LogH4 : Rat := ((2709960868049265939620956 : Rat) / 24001950177746819645995617)
def q11EdgeS000G019082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082E2LogP1 : Rat := ((129232544898857936864329 : Rat) / 6545986412112768994362441)
def q11EdgeS000G019082E2LogP2 : Rat := ((16701050661035332559082829709950058676952620241 : Rat) / 42849938107565002353595603624392900250040071478481)
def q11EdgeS000G019082E2LogP3 : Rat := ((2158319279410349641141161454068426517356552807026270369808863876283289 : Rat) / 280495112611993644242267784190880452307618795748813330880013168564846132121)
def q11EdgeS000G019082E2LogP4 : Rat := ((278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081 : Rat) / 1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361)
def q11EdgeS000G019082E2LogP5 : Rat := ((36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649 : Rat) / 12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201)
def q11EdgeS000G019082E2LogP6 : Rat := ((4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521 : Rat) / 78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641)
theorem q11EdgeS000G019082E2LogH6_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 6 0 = q11EdgeS000G019082E2LogH6 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G019082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G019082E2LogH5_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 5 1 = q11EdgeS000G019082E2LogH5 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129232544898857936864329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6545986412112768994362441 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH6)) = q11EdgeS000G019082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 5 0 q11EdgeS000G019082E2LogH6 q11EdgeS000G019082E2LogH5 q11EdgeS000G019082E2LogH6_exact hBridge32
theorem q11EdgeS000G019082E2LogH4_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 4 2 = q11EdgeS000G019082E2LogH4 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH4 = N3.frac (2709960868049265939620956) (24001950177746819645995617) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72005850533240458937986851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129232544898857936864329 : Int) * (1 : Int) * (72005850533240458937986851 : Int) = (129232544898857936864329 : Int) * 6545986412112768994362441 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH5) = N3.frac (129232544898857936864329) (72005850533240458937986851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72005850533240458937986851 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (24001950177746819645995617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72005850533240458937986851 + (129232544898857936864329 : Int) * 9) * (24001950177746819645995617 : Int) = (2709960868049265939620956 : Int) * 9 * 72005850533240458937986851 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH5)) = N3.frac (2709960868049265939620956) (24001950177746819645995617) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (24001950177746819645995617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (24001950177746819645995617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2709960868049265939620956 : Int) * 24001950177746819645995617 = (2709960868049265939620956 : Int) * 24001950177746819645995617 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH5)) = q11EdgeS000G019082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 4 1 q11EdgeS000G019082E2LogH5 q11EdgeS000G019082E2LogH4 q11EdgeS000G019082E2LogH5_exact hBridge32
theorem q11EdgeS000G019082E2LogH3_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 3 3 = q11EdgeS000G019082E2LogH3 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH3 = N3.frac (159567945704618615490017050804712378706647796370765) (1099815078094168393742287159692751106417695167947679) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E2LogH4 = N3.frac (2709960868049265939620956) (24001950177746819645995617) := rfl
  have hInt19 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (24001950177746819645995617 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (157116439727738341963183879956107300916813595421097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129232544898857936864329 : Int) * (2709960868049265939620956 : Int) * (157116439727738341963183879956107300916813595421097 : Int) = (350215139554324789547595835515011112833457278524 : Int) * 6545986412112768994362441 * 24001950177746819645995617 := rfl
  have hBridge23 : ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH4) = N3.frac (350215139554324789547595835515011112833457278524) (157116439727738341963183879956107300916813595421097) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (157116439727738341963183879956107300916813595421097 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099815078094168393742287159692751106417695167947679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 157116439727738341963183879956107300916813595421097 + (350215139554324789547595835515011112833457278524 : Int) * 7) * (1099815078094168393742287159692751106417695167947679 : Int) = (159567945704618615490017050804712378706647796370765 : Int) * 7 * 157116439727738341963183879956107300916813595421097 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH4)) = N3.frac (159567945704618615490017050804712378706647796370765) (1099815078094168393742287159692751106417695167947679) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1099815078094168393742287159692751106417695167947679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1099815078094168393742287159692751106417695167947679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159567945704618615490017050804712378706647796370765 : Int) * 1099815078094168393742287159692751106417695167947679 = (159567945704618615490017050804712378706647796370765 : Int) * 1099815078094168393742287159692751106417695167947679 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH4)) = q11EdgeS000G019082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 3 2 q11EdgeS000G019082E2LogH4 q11EdgeS000G019082E2LogH3 q11EdgeS000G019082E2LogH4_exact hBridge32
theorem q11EdgeS000G019082E2LogH2_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 2 4 = q11EdgeS000G019082E2LogH2 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH2 = N3.frac (7302481415579623455694533797940924372999982656252285299967366168982985432864) (35996872785205851011091032304496324712811078787764377462935023299155253622195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E2LogH3 = N3.frac (159567945704618615490017050804712378706647796370765) (1099815078094168393742287159692751106417695167947679) := rfl
  have hInt19 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1099815078094168393742287159692751106417695167947679 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7199374557041170202218206460899264942562215757552875492587004659831050724439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129232544898857936864329 : Int) * (159567945704618615490017050804712378706647796370765 : Int) * (7199374557041170202218206460899264942562215757552875492587004659831050724439 : Int) = (20621371707690650695265467408331886087553379739881961476072301830386941685 : Int) * 6545986412112768994362441 * 1099815078094168393742287159692751106417695167947679 := rfl
  have hBridge23 : ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH3) = N3.frac (20621371707690650695265467408331886087553379739881961476072301830386941685) (7199374557041170202218206460899264942562215757552875492587004659831050724439) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7199374557041170202218206460899264942562215757552875492587004659831050724439 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35996872785205851011091032304496324712811078787764377462935023299155253622195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7199374557041170202218206460899264942562215757552875492587004659831050724439 + (20621371707690650695265467408331886087553379739881961476072301830386941685 : Int) * 5) * (35996872785205851011091032304496324712811078787764377462935023299155253622195 : Int) = (7302481415579623455694533797940924372999982656252285299967366168982985432864 : Int) * 5 * 7199374557041170202218206460899264942562215757552875492587004659831050724439 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH3)) = N3.frac (7302481415579623455694533797940924372999982656252285299967366168982985432864) (35996872785205851011091032304496324712811078787764377462935023299155253622195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35996872785205851011091032304496324712811078787764377462935023299155253622195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35996872785205851011091032304496324712811078787764377462935023299155253622195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7302481415579623455694533797940924372999982656252285299967366168982985432864 : Int) * 35996872785205851011091032304496324712811078787764377462935023299155253622195 = (7302481415579623455694533797940924372999982656252285299967366168982985432864 : Int) * 35996872785205851011091032304496324712811078787764377462935023299155253622195 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH3)) = q11EdgeS000G019082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 2 3 q11EdgeS000G019082E2LogH3 q11EdgeS000G019082E2LogH2 q11EdgeS000G019082E2LogH3_exact hBridge32
theorem q11EdgeS000G019082E2LogH1_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 1 5 = q11EdgeS000G019082E2LogH1 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH1 = N3.frac (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921) (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E2LogH2 = N3.frac (7302481415579623455694533797940924372999982656252285299967366168982985432864) (35996872785205851011091032304496324712811078787764377462935023299155253622195) := rfl
  have hInt19 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35996872785205851011091032304496324712811078787764377462935023299155253622195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129232544898857936864329 : Int) * (7302481415579623455694533797940924372999982656252285299967366168982985432864 : Int) * (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) = (943718257411969352939480932091184076370813705510700095954014516304894223247723064789096424905908256 : Int) * 6545986412112768994362441 * 35996872785205851011091032304496324712811078787764377462935023299155253622195 := rfl
  have hBridge23 : ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH2) = N3.frac (943718257411969352939480932091184076370813705510700095954014516304894223247723064789096424905908256) (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 + (943718257411969352939480932091184076370813705510700095954014516304894223247723064789096424905908256 : Int) * 3) * (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) = (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921 : Int) * 3 * 235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH2)) = N3.frac (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921) (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921 : Int) * 235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 = (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921 : Int) * 235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH2)) = q11EdgeS000G019082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 1 4 q11EdgeS000G019082E2LogH2 q11EdgeS000G019082E2LogH1 q11EdgeS000G019082E2LogH2_exact hBridge32
theorem q11EdgeS000G019082E2LogH0_exact : hsum (q11EdgeS000G019082E2LogY ^ 2) 0 6 = q11EdgeS000G019082E2LogH0 := by
  have hBridge1 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt2 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge6 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge8 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G019082E2LogH0 = N3.frac (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804) (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G019082E2LogH1 = N3.frac (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921) (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995) := rfl
  have hInt19 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (129232544898857936864329 : Int) * (79488731634248444848165728675712317568274654079444714570020209422178649185300450863022068258209900921 : Int) * (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) = (10272531079876281376495030822506458162041050437152264949670497445390780475798155489004831883437102773019440856164864509147009 : Int) * 6545986412112768994362441 * 235635040130509426485678743230863400475711521121802043422198584717621264886158183394698915499911977995 := rfl
  have hBridge23 : ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH1) = N3.frac (10272531079876281376495030822506458162041050437152264949670497445390780475798155489004831883437102773019440856164864509147009) (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 + (10272531079876281376495030822506458162041050437152264949670497445390780475798155489004831883437102773019440856164864509147009 : Int) * 1) * (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) = (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804 : Int) * 1 * 1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH1)) = N3.frac (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804) (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804 : Int) * 1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 = (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804 : Int) * 1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G019082E2LogY ^ 2) * q11EdgeS000G019082E2LogH1)) = q11EdgeS000G019082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 0 5 q11EdgeS000G019082E2LogH1 q11EdgeS000G019082E2LogH0 q11EdgeS000G019082E2LogH1_exact hBridge32
theorem q11EdgeS000G019082E2LogP0_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G019082E2LogP0 := by
  have hBridge1 : q11EdgeS000G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G019082E2LogP1_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G019082E2LogP1 := by
  have hBridge1 : q11EdgeS000G019082E2LogP1 = N3.frac (129232544898857936864329) (6545986412112768994362441) := rfl
  have hBridge2 : q11EdgeS000G019082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt4 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge8 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge10 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (129232544898857936864329 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 1 * 6545986412112768994362441 := rfl
  have hBridge15 : (q11EdgeS000G019082E2LogP0 * (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (129232544898857936864329 : Int) * 6545986412112768994362441 = (129232544898857936864329 : Int) * 6545986412112768994362441 := rfl
  have hBridge19 : (q11EdgeS000G019082E2LogP0 * (q11EdgeS000G019082E2LogY ^ 2)) = q11EdgeS000G019082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 0 q11EdgeS000G019082E2LogP0 q11EdgeS000G019082E2LogP1 q11EdgeS000G019082E2LogP0_exact hBridge19
theorem q11EdgeS000G019082E2LogP2_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G019082E2LogP2 := by
  have hBridge1 : q11EdgeS000G019082E2LogP2 = N3.frac (16701050661035332559082829709950058676952620241) (42849938107565002353595603624392900250040071478481) := rfl
  have hBridge2 : q11EdgeS000G019082E2LogP1 = N3.frac (129232544898857936864329) (6545986412112768994362441) := rfl
  have hBridge3 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt4 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge8 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge10 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge9.trans hBridge8
  have hInt11 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (42849938107565002353595603624392900250040071478481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (129232544898857936864329 : Int) * (129232544898857936864329 : Int) * (42849938107565002353595603624392900250040071478481 : Int) = (16701050661035332559082829709950058676952620241 : Int) * 6545986412112768994362441 * 6545986412112768994362441 := rfl
  have hBridge15 : (q11EdgeS000G019082E2LogP1 * (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (16701050661035332559082829709950058676952620241) (42849938107565002353595603624392900250040071478481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (42849938107565002353595603624392900250040071478481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (42849938107565002353595603624392900250040071478481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16701050661035332559082829709950058676952620241 : Int) * 42849938107565002353595603624392900250040071478481 = (16701050661035332559082829709950058676952620241 : Int) * 42849938107565002353595603624392900250040071478481 := rfl
  have hBridge19 : (q11EdgeS000G019082E2LogP1 * (q11EdgeS000G019082E2LogY ^ 2)) = q11EdgeS000G019082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 1 q11EdgeS000G019082E2LogP1 q11EdgeS000G019082E2LogP2 q11EdgeS000G019082E2LogP1_exact hBridge19
theorem q11EdgeS000G019082E2LogP3_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G019082E2LogP3 := by
  have hBridge1 : q11EdgeS000G019082E2LogP3 = N3.frac (2158319279410349641141161454068426517356552807026270369808863876283289) (280495112611993644242267784190880452307618795748813330880013168564846132121) := rfl
  have hBridge2 : q11EdgeS000G019082E2LogP2 = N3.frac (16701050661035332559082829709950058676952620241) (42849938107565002353595603624392900250040071478481) := rfl
  have hBridge3 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt4 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge8 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge10 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge9.trans hBridge8
  have hInt11 : (42849938107565002353595603624392900250040071478481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280495112611993644242267784190880452307618795748813330880013168564846132121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16701050661035332559082829709950058676952620241 : Int) * (129232544898857936864329 : Int) * (280495112611993644242267784190880452307618795748813330880013168564846132121 : Int) = (2158319279410349641141161454068426517356552807026270369808863876283289 : Int) * 42849938107565002353595603624392900250040071478481 * 6545986412112768994362441 := rfl
  have hBridge15 : (q11EdgeS000G019082E2LogP2 * (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (2158319279410349641141161454068426517356552807026270369808863876283289) (280495112611993644242267784190880452307618795748813330880013168564846132121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280495112611993644242267784190880452307618795748813330880013168564846132121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280495112611993644242267784190880452307618795748813330880013168564846132121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2158319279410349641141161454068426517356552807026270369808863876283289 : Int) * 280495112611993644242267784190880452307618795748813330880013168564846132121 = (2158319279410349641141161454068426517356552807026270369808863876283289 : Int) * 280495112611993644242267784190880452307618795748813330880013168564846132121 := rfl
  have hBridge19 : (q11EdgeS000G019082E2LogP2 * (q11EdgeS000G019082E2LogY ^ 2)) = q11EdgeS000G019082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 2 q11EdgeS000G019082E2LogP2 q11EdgeS000G019082E2LogP3 q11EdgeS000G019082E2LogP2_exact hBridge19
theorem q11EdgeS000G019082E2LogP4_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G019082E2LogP4 := by
  have hBridge1 : q11EdgeS000G019082E2LogP4 = N3.frac (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081) (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361) := rfl
  have hBridge2 : q11EdgeS000G019082E2LogP3 = N3.frac (2158319279410349641141161454068426517356552807026270369808863876283289) (280495112611993644242267784190880452307618795748813330880013168564846132121) := rfl
  have hBridge3 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt4 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge8 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge10 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge9.trans hBridge8
  have hInt11 : (280495112611993644242267784190880452307618795748813330880013168564846132121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2158319279410349641141161454068426517356552807026270369808863876283289 : Int) * (129232544898857936864329 : Int) * (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 : Int) = (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081 : Int) * 280495112611993644242267784190880452307618795748813330880013168564846132121 * 6545986412112768994362441 := rfl
  have hBridge15 : (q11EdgeS000G019082E2LogP3 * (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081) (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081 : Int) * 1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 = (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081 : Int) * 1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 := rfl
  have hBridge19 : (q11EdgeS000G019082E2LogP3 * (q11EdgeS000G019082E2LogY ^ 2)) = q11EdgeS000G019082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 3 q11EdgeS000G019082E2LogP3 q11EdgeS000G019082E2LogP4 q11EdgeS000G019082E2LogP3_exact hBridge19
theorem q11EdgeS000G019082E2LogP5_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G019082E2LogP5 := by
  have hBridge1 : q11EdgeS000G019082E2LogP5 = N3.frac (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649) (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201) := rfl
  have hBridge2 : q11EdgeS000G019082E2LogP4 = N3.frac (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081) (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361) := rfl
  have hBridge3 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt4 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge8 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge10 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge9.trans hBridge8
  have hInt11 : (1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (278925093182468718639451477751955073139651074914634250241131886010352042964698007155562898081 : Int) * (129232544898857936864329 : Int) * (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 : Int) = (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649 : Int) * 1836117195822151375213081116084649873836713151598457481211937023773672193918115714763887653246067361 * 6545986412112768994362441 := rfl
  have hBridge15 : (q11EdgeS000G019082E2LogP4 * (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649) (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649 : Int) * 12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 = (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649 : Int) * 12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 := rfl
  have hBridge19 : (q11EdgeS000G019082E2LogP4 * (q11EdgeS000G019082E2LogY ^ 2)) = q11EdgeS000G019082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 4 q11EdgeS000G019082E2LogP4 q11EdgeS000G019082E2LogP5 q11EdgeS000G019082E2LogP4_exact hBridge19
theorem q11EdgeS000G019082E2LogP6_exact : (q11EdgeS000G019082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G019082E2LogP6 := by
  have hBridge1 : q11EdgeS000G019082E2LogP6 = N3.frac (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521) (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641) := rfl
  have hBridge2 : q11EdgeS000G019082E2LogP5 = N3.frac (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649) (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201) := rfl
  have hBridge3 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hInt4 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge8 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge10 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge9.trans hBridge8
  have hInt11 : (12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (36046199628121522507881083920576643652733889004458148357865079365178021087644819532516939589817309378026544951452649 : Int) * (129232544898857936864329 : Int) * (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 : Int) = (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521 : Int) * 12019198214898403160456391756613384775597506115014828399468664743308719711640461273315548717608714973503016787686362734388201 * 6545986412112768994362441 := rfl
  have hBridge15 : (q11EdgeS000G019082E2LogP5 * (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521) (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521 : Int) * 78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 = (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521 : Int) * 78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 := rfl
  have hBridge19 : (q11EdgeS000G019082E2LogP5 * (q11EdgeS000G019082E2LogY ^ 2)) = q11EdgeS000G019082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2LogY ^ 2) 5 q11EdgeS000G019082E2LogP5 q11EdgeS000G019082E2LogP6 q11EdgeS000G019082E2LogP5_exact hBridge19
def q11EdgeS000G019082E2LogPositive : QI := ⟨((-30864592837 : Rat) / 17179869184), ((-1975333941529 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082E2LogPositive_exact : logPos q11EdgeS000G019082E2LogArgument q11EdgeS000G019082E2LogK = q11EdgeS000G019082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G019082E2LogArgument q11EdgeS000G019082E2LogK q11EdgeS000G019082E2LogDown q11EdgeS000G019082E2LogUp q11EdgeS000G019082E2LogY q11EdgeS000G019082E2LogH0 q11EdgeS000G019082E2LogP6 q11EdgeS000G019082E2LogPositive
    q11EdgeS000G019082E2LogDown_exact q11EdgeS000G019082E2LogUp_exact q11EdgeS000G019082E2LogY_exact q11EdgeS000G019082E2LogH0_exact q11EdgeS000G019082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2LogDown = N3.frac (1459000911203) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082E2LogUp = N3.frac (364750227801) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G019082E2LogY = N3.frac (359489283427) (2558512538979) := rfl
  have hBridge7 : q11EdgeS000G019082E2LogH0 = N3.frac (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804) (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795) := rfl
  have hBridge8 : q11EdgeS000G019082E2LogP6 = N3.frac (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521) (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1459000911203 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1459000911202 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G019082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2558512538979 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2558512538978 rfl
  have hInt15 : (0 : Int) * 2558512538979 ≤ (359489283427 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 359489283427 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G019082E2LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (359489283427 : Int) * (1552736301991838020301731972921224171030387668530721909548149139503343143469657352231166917309888857705906595275914748755632804 : Int) * (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) = (558192060554135722720923905272465845163346155202126417198473243514183485316800776070804334759760507957707929041131896382103176639894739308 : Int) * 2558512538979 * 1542463770911961738925236942098717712868346618093569644598478642057952362993859196742162085426451754932887154419749884246485795 := rfl
  have hBridge21 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0) = N3.frac (558192060554135722720923905272465845163346155202126417198473243514183485316800776070804334759760507957707929041131896382103176639894739308) (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (558192060554135722720923905272465845163346155202126417198473243514183485316800776070804334759760507957707929041131896382103176639894739308 : Int) * (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) = (1116384121108271445441847810544931690326692310404252834396946487028366970633601552141608669519521015915415858082263792764206353279789478616 : Int) * 1 * 3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) = N3.frac (1116384121108271445441847810544931690326692310404252834396946487028366970633601552141608669519521015915415858082263792764206353279789478616) (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (201297391263314649408864538592634727934411956290687140803904022883798800778674407413161128915793206630429684741732323147728396056543981845648283539456673952367539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (359489283427 : Int) * (4658342111874410924379787481519795860230912258551727913340502195790562194707259486637906201040027812618135306940171471483309853216580657521 : Int) * (201297391263314649408864538592634727934411956290687140803904022883798800778674407413161128915793206630429684741732323147728396056543981845648283539456673952367539 : Int) = (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * 2558512538979 * 78677508199214995944582335114157107897531103542711734186384993637005148031073032596075020682285107247136173599156311499832238499746691628054187958641 := rfl
  have hBridge31 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) = N3.frac (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467) (201297391263314649408864538592634727934411956290687140803904022883798800778674407413161128915793206630429684741732323147728396056543981845648283539456673952367539) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2558512538979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (359489283427 : Int) * (359489283427 : Int) * (6545986412112768994362441 : Int) = (129232544898857936864329 : Int) * 2558512538979 * 2558512538979 := rfl
  have hBridge36 : (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) = N3.frac (129232544898857936864329) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G019082E2LogY ^ 2) = (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogY) := pow_two q11EdgeS000G019082E2LogY
  have hBridge38 : (q11EdgeS000G019082E2LogY ^ 2) = N3.frac (129232544898857936864329) (6545986412112768994362441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 6545986412112768994362441 - (129232544898857936864329 : Int) * 1) * (6545986412112768994362441 : Int) = (6416753867213911057498112 : Int) * 1 * 6545986412112768994362441 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2)) = N3.frac (6416753867213911057498112) (6545986412112768994362441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (201297391263314649408864538592634727934411956290687140803904022883798800778674407413161128915793206630429684741732323147728396056543981845648283539456673952367539 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6545986412112768994362441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (197323326467469312030530302362212634707892972519899627432677133188397977228412685560171223348769856528280052636377213908188519666098513121933404003814038199861248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6416753867213911057498112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * 6545986412112768994362441 * (197323326467469312030530302362212634707892972519899627432677133188397977228412685560171223348769856528280052636377213908188519666098513121933404003814038199861248 : Int) = (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * 201297391263314649408864538592634727934411956290687140803904022883798800778674407413161128915793206630429684741732323147728396056543981845648283539456673952367539 * (6416753867213911057498112 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))) = N3.frac (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467) (197323326467469312030530302362212634707892972519899627432677133188397977228412685560171223348769856528280052636377213908188519666098513121933404003814038199861248) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (197323326467469312030530302362212634707892972519899627432677133188397977228412685560171223348769856528280052636377213908188519666098513121933404003814038199861248 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * (98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 : Int) = (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * 1 * 197323326467469312030530302362212634707892972519899627432677133188397977228412685560171223348769856528280052636377213908188519666098513121933404003814038199861248 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2)))) = N3.frac (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467) (98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (-3 : Rat) = N3.frac (-3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (-3 : Int)
  have hBridge60 : (q11EdgeS000G019082E2LogK : Rat) = (-3 : Rat) := by simp only [q11EdgeS000G019082E2LogK, Int.cast_ofNat, Int.cast_neg]
  have hBridge61 : (q11EdgeS000G019082E2LogK : Rat) = N3.frac (-3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (-3 : Int) * 1 < (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hBridge65 : (q11EdgeS000G019082E2LogK : Rat) < (0 : Rat) := by simpa only [hBridge61, hBridge1] using N3.lt hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((364750227801 : Int) * 1099511627776 - (1459000911203 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G019082E2LogUp - q11EdgeS000G019082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1459000911203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1459000911203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1459000911203 : Int) = (1 : Int) * 1099511627776 * (1459000911203 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G019082E2LogUp - q11EdgeS000G019082E2LogDown) / q11EdgeS000G019082E2LogDown) = N3.frac (1) (1459000911203) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((1116384121108271445441847810544931690326692310404252834396946487028366970633601552141608669519521015915415858082263792764206353279789478616 : Int) * 98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 - (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * 3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305) * (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 : Int) = (88804489165139056038278132444396232807425162096449078698150570094485040743693847101820280235094585753259446360001672688917537101431972200650146488998813284031733 : Int) * 3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 * 98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) = N3.frac (88804489165139056038278132444396232807425162096449078698150570094485040743693847101820280235094585753259446360001672688917537101431972200650146488998813284031733) (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (-3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (-1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G019082E2LogK : Rat) * L2.hi) = N3.frac (-1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((88804489165139056038278132444396232807425162096449078698150570094485040743693847101820280235094585753259446360001672688917537101431972200650146488998813284031733 : Int) * 500000000000000000000 + (-1039720770839917964127 : Int) * 313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440) * (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 : Int) = (-53785421698001165155728518302512702259452070505063127486500014167518990787280248864219498443400820781007582746108266750191306932174895789352553599875259881436763442713875834651 : Int) * 313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogK : Rat) * L2.hi)) = N3.frac (-53785421698001165155728518302512702259452070505063127486500014167518990787280248864219498443400820781007582746108266750191306932174895789352553599875259881436763442713875834651) (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3453158213180712960534280291338721107388127019098243480071849830796964601497221997302996408603472489244900921136601243393299094156723979633834570066745668497571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((1116384121108271445441847810544931690326692310404252834396946487028366970633601552141608669519521015915415858082263792764206353279789478616 : Int) * 98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 + (1674624067755549851023030486134096418709731694581270820379451088221069259144789164886408781627519400502243690276850942244043223923037131607372788204467 : Int) * 3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305) * (3453158213180712960534280291338721107388127019098243480071849830796964601497221997302996408603472489244900921136601243393299094156723979633834570066745668497571840 : Int) = (976849380933753301163947946459970694911063532370621084300345228465897024356107166260158324128089057999780267995175457897472474072834719881764210591503041298661753 : Int) * 3946412898799085834939311903388156268410993406620406931995016263492395833901251335242418602402380573480391401201368717845617725623707303305 * 98661663233734656015265151181106317353946486259949813716338566594198988614206342780085611674384928264140026318188606954094259833049256560966702001907019099930624 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) = N3.frac (976849380933753301163947946459970694911063532370621084300345228465897024356107166260158324128089057999780267995175457897472474072834719881764210591503041298661753) (3453158213180712960534280291338721107388127019098243480071849830796964601497221997302996408603472489244900921136601243393299094156723979633834570066745668497571840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3453158213180712960534280291338721107388127019098243480071849830796964601497221997302996408603472489244900921136601243393299094156723979633834570066745668497571840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1459000911203 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((976849380933753301163947946459970694911063532370621084300345228465897024356107166260158324128089057999780267995175457897472474072834719881764210591503041298661753 : Int) * 1459000911203 + (1 : Int) * 3453158213180712960534280291338721107388127019098243480071849830796964601497221997302996408603472489244900921136601243393299094156723979633834570066745668497571840) * (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 : Int) = (88804489176010917967147405990011626820926487300547703332898478971977614832389516807085346116440609495174600780147431653182746092617252280426602352710821600437003 : Int) * 3453158213180712960534280291338721107388127019098243480071849830796964601497221997302996408603472489244900921136601243393299094156723979633834570066745668497571840 * 1459000911203 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogUp - q11EdgeS000G019082E2LogDown) / q11EdgeS000G019082E2LogDown)) = N3.frac (88804489176010917967147405990011626820926487300547703332898478971977614832389516807085346116440609495174600780147431653182746092617252280426602352710821600437003) (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (-3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (-2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G019082E2LogK : Rat) * L2.lo) = N3.frac (-2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((88804489176010917967147405990011626820926487300547703332898478971977614832389516807085346116440609495174600780147431653182746092617252280426602352710821600437003 : Int) * 1000000000000000000000 + (-2079441541679835928251 : Int) * 313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440) * (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 : Int) = (-53785421696964343606330950175129283976595411759218537608899852539578613071425015270796291260089202954433294569940919396389128794946641951353375218186862184166981517597421476069 : Int) * 313923473925519360048570935576247373398920638099840316370168166436087691045201999754817855327588408113172811012418294853936281286974907239439506369704151681597440 * 1000000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogUp - q11EdgeS000G019082E2LogDown) / q11EdgeS000G019082E2LogDown)) + ((q11EdgeS000G019082E2LogK : Rat) * L2.lo)) = N3.frac (-53785421696964343606330950175129283976595411759218537608899852539578613071425015270796291260089202954433294569940919396389128794946641951353375218186862184166981517597421476069) (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (-1975333941568 : Int) * 29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 ≤ (-53785421698001165155728518302512702259452070505063127486500014167518990787280248864219498443400820781007582746108266750191306932174895789352553599875259881436763442713875834651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26975135051677278034706184880763835057876248428680648228966677104342280560396344132031826715289762524658037117600644615556190354858313125482055155954573684616654020928365133824 rfl
  have hInt114 : (-53785421698001165155728518302512702259452070505063127486500014167518990787280248864219498443400820781007582746108266750191306932174895789352553599875259881436763442713875834651 : Int) * 1099511627776 < ((-1975333941568 : Int)+1) * 29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2962940388302214157425900497525137167210024583465378036193708641286809848424952536480313113162195951711135075203529316894703169976787738874892396698181259383345979071634866175 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogK : Rat) * L2.hi))) = N3.frac (-1975333941568) 1099511627776 := root129_rdn_cert (-1975333941568 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((-1975333941529 : Int)-1) * 29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 < (-53785421696964343606330950175129283976595411759218537608899852539578613071425015270796291260089202954433294569940919396389128794946641951353375218186862184166981517597421476069 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29325617823811098648885296360586543428729566210417962170290803406701537298655368906023451982830202788899831750081101540579118687720505680717631493497881313952324187033180307455 rfl
  have hInt118 : (-53785421696964343606330950175129283976595411759218537608899852539578613071425015270796291260089202954433294569940919396389128794946641951353375218186862184166981517597421476069 : Int) * 1099511627776 ≤ (-1975333941529 : Int) * 29938075439979492192132085378288972225086273012146026265160385745629090408821296668512139828451958476369172192804173932450893524835100864356947552652754944000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 612457616168393543246789017702428796356706801728064094869582338927553110165927762488687845621755687469340442723072391871774837114595183639316059154873630047675812966819692544 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogUp - q11EdgeS000G019082E2LogDown) / q11EdgeS000G019082E2LogDown)) + ((q11EdgeS000G019082E2LogK : Rat) * L2.lo))) = N3.frac (-1975333941529) 1099511627776 := root129_rup_cert (-1975333941529 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G019082E2LogPositive.lo = N3.frac (-30864592837) (17179869184) := rfl
  have hBridge121 : q11EdgeS000G019082E2LogPositive.hi = N3.frac (-1975333941529) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (-1975333941568 : Int) * 17179869184 = (-30864592837 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) - ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogK : Rat) * L2.hi))) = q11EdgeS000G019082E2LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (-1975333941529 : Int) * 1099511627776 = (-1975333941529 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogH0)) + ((2 : Rat) * ((q11EdgeS000G019082E2LogY * q11EdgeS000G019082E2LogP6) / ((1 : Rat) - (q11EdgeS000G019082E2LogY ^ 2))))) + ((q11EdgeS000G019082E2LogUp - q11EdgeS000G019082E2LogDown) / q11EdgeS000G019082E2LogDown)) + ((q11EdgeS000G019082E2LogK : Rat) * L2.lo))) = q11EdgeS000G019082E2LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_neg (not_le_of_gt hBridge65), abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G019082E2LogValue : QI := ⟨((-30864592837 : Rat) / 17179869184), ((-1975333941529 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G019082E2LogValue_exact : logI q11EdgeS000G019082E2LogArgument = q11EdgeS000G019082E2LogValue := by
  refine q11LogI082_exact q11EdgeS000G019082E2LogArgument q11EdgeS000G019082E2LogK q11EdgeS000G019082E2LogPositive q11EdgeS000G019082E2LogValue q11EdgeS000G019082E2LogK_exact q11EdgeS000G019082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2LogArgument = N3.frac (16205412713678558962259165484097429339601) (97699951109127973476262091083890025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (97699951109127973476262091083890025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97699951109127973476262091083890024999999 rfl
  have hInt7 : (0 : Int) * 97699951109127973476262091083890025000000 < (16205412713678558962259165484097429339601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16205412713678558962259165484097429339600 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G019082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082E2LogPositive.lo = N3.frac (-30864592837) (17179869184) := rfl
  have hBridge10 : q11EdgeS000G019082E2LogPositive.hi = N3.frac (-1975333941529) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G019082E2LogValue.lo = N3.frac (-30864592837) (17179869184) := rfl
  have hBridge12 : q11EdgeS000G019082E2LogValue.hi = N3.frac (-1975333941529) (1099511627776) := rfl
  have hInt13 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-30864592837 : Int) * 17179869184 = (-30864592837 : Int) * 17179869184 := rfl
  have hBridge16 : q11EdgeS000G019082E2LogPositive.lo = q11EdgeS000G019082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-1975333941529 : Int) * 1099511627776 = (-1975333941529 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G019082E2LogPositive.hi = q11EdgeS000G019082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G019082E2AtanMagnitude : Rat := ((126849671016394649801 : Rat) / 10703909412500000000)
def q11EdgeS000G019082E2AtanReduced : Rat := ((10703909412500000000 : Rat) / 126849671016394649801)
def q11EdgeS000G019082E2AtanRatio : Rat := ((10703909412500000000 : Rat) / 126849671016394649801)
def q11EdgeS000G019082E2AtanDown : Rat := ((92779687699 : Rat) / 1099511627776)
def q11EdgeS000G019082E2AtanUp : Rat := ((23194921925 : Rat) / 274877906944)
def q11EdgeS000G019082E2AtanIndex : Nat := 0
theorem q11EdgeS000G019082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G019082E2AtanArgument = q11EdgeS000G019082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS000G019082E2AtanArgument = N3.frac (126849671016394649801) (10703909412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (0 : Int) * 10703909412500000000 ≤ (126849671016394649801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126849671016394649801 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G019082E2AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G019082E2AtanMagnitude = N3.frac (126849671016394649801) (10703909412500000000) := rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126849671016394649801 : Int) * 10703909412500000000 = (126849671016394649801 : Int) * 10703909412500000000 := rfl
  have hBridge11 : q11EdgeS000G019082E2AtanArgument = q11EdgeS000G019082E2AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G019082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS000G019082E2AtanMagnitude = q11EdgeS000G019082E2AtanReduced := by
  have hBridge1 : q11EdgeS000G019082E2AtanMagnitude = N3.frac (126849671016394649801) (10703909412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt5 : (1 : Int) * 10703909412500000000 < (126849671016394649801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116145761603894649800 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (10703909412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 10703909412500000000 * (126849671016394649801 : Int) = (10703909412500000000 : Int) * 1 * (126849671016394649801 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G019082E2AtanMagnitude) = N3.frac (10703909412500000000) (126849671016394649801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G019082E2AtanReduced = N3.frac (10703909412500000000) (126849671016394649801) := rfl
  have hInt14 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (10703909412500000000 : Int) * 126849671016394649801 = (10703909412500000000 : Int) * 126849671016394649801 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G019082E2AtanMagnitude) = q11EdgeS000G019082E2AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G019082E2AtanIndex_exact : atIdx q11EdgeS000G019082E2AtanReduced = q11EdgeS000G019082E2AtanIndex := by
  have hBridge1 : q11EdgeS000G019082E2AtanReduced = N3.frac (10703909412500000000) (126849671016394649801) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (126849671016394649801 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126849671016394649800 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (10703909412500000000 : Int) * 8 < (1 : Int) * 126849671016394649801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 41218395716394649800 rfl
  have hBridge13 : q11EdgeS000G019082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G019082E2AtanIndex]
theorem q11EdgeS000G019082E2AtanRatio_exact : (q11EdgeS000G019082E2AtanReduced - (q11EdgeS000G019082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS000G019082E2AtanReduced * ((q11EdgeS000G019082E2AtanIndex : Rat) / 4)) = q11EdgeS000G019082E2AtanRatio := by
  have hBridge1 : q11EdgeS000G019082E2AtanReduced = N3.frac (10703909412500000000) (126849671016394649801) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G019082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G019082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G019082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((10703909412500000000 : Int) * 1 - (0 : Int) * 126849671016394649801) * (126849671016394649801 : Int) = (10703909412500000000 : Int) * 126849671016394649801 * 1 := rfl
  have hBridge16 : (q11EdgeS000G019082E2AtanReduced - ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (10703909412500000000) (126849671016394649801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10703909412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 126849671016394649801 * 1 := rfl
  have hBridge22 : (q11EdgeS000G019082E2AtanReduced * ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G019082E2AtanReduced * ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (10703909412500000000 : Int) * 1 * (126849671016394649801 : Int) = (10703909412500000000 : Int) * 126849671016394649801 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082E2AtanReduced - ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082E2AtanReduced * ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (10703909412500000000) (126849671016394649801) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G019082E2AtanRatio = N3.frac (10703909412500000000) (126849671016394649801) := rfl
  have hInt35 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (126849671016394649801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (10703909412500000000 : Int) * 126849671016394649801 = (10703909412500000000 : Int) * 126849671016394649801 := rfl
  have hBridge38 : ((q11EdgeS000G019082E2AtanReduced - ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G019082E2AtanReduced * ((q11EdgeS000G019082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G019082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G019082E2AtanDown_exact : rdn q11EdgeS000G019082E2AtanRatio = q11EdgeS000G019082E2AtanDown := by
  have hBridge1 : q11EdgeS000G019082E2AtanRatio = N3.frac (10703909412500000000) (126849671016394649801) := rfl
  have hInt2 : 0 < (126849671016394649801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (92779687699 : Int) * 126849671016394649801 ≤ (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82735324128747502101 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 < ((92779687699 : Int)+1) * 126849671016394649801 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44114346887647147699 rfl
  have hBridge5 : (rdn q11EdgeS000G019082E2AtanRatio) = N3.frac (92779687699) 1099511627776 := root129_rdn_cert (92779687699 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92779687699 : Int) * 1099511627776 = (92779687699 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G019082E2AtanRatio) = q11EdgeS000G019082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G019082E2AtanUp_exact : rup q11EdgeS000G019082E2AtanRatio = q11EdgeS000G019082E2AtanUp := by
  have hBridge1 : q11EdgeS000G019082E2AtanRatio = N3.frac (10703909412500000000) (126849671016394649801) := rfl
  have hInt2 : 0 < (126849671016394649801 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((92779687700 : Int)-1) * 126849671016394649801 < (10703909412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 82735324128747502100 rfl
  have hInt4 : (10703909412500000000 : Int) * 1099511627776 ≤ (92779687700 : Int) * 126849671016394649801 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44114346887647147700 rfl
  have hBridge5 : (rup q11EdgeS000G019082E2AtanRatio) = N3.frac (92779687700) 1099511627776 := root129_rup_cert (92779687700 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G019082E2AtanUp = N3.frac (23194921925) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (92779687700 : Int) * 274877906944 = (23194921925 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G019082E2AtanRatio) = q11EdgeS000G019082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G019082E2AtanH0 : Rat := ((8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G019082E2AtanH1 : Rat := ((2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G019082E2AtanH2 : Rat := ((1218231852303847484462614804459132131170122437457887700469574952506527752093 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G019082E2AtanH3 : Rat := ((143892028390992993615801048244143176459962327839535 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G019082E2AtanH4 : Rat := ((13220711381715205174536527 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G019082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G019082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G019082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G019082E2AtanP1 : Rat := ((8608070449523971914601 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G019082E2AtanP2 : Rat := ((74098876863967835909640186018988637636989201 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G019082E2AtanP3 : Rat := ((637848352275637051560451689104175813211115199064539089065131223801 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G019082E2AtanP4 : Rat := ((5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G019082E2AtanP5 : Rat := ((47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G019082E2AtanP6 : Rat := ((406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G019082E2AtanH6_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 6 0 = q11EdgeS000G019082E2AtanH6 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G019082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G019082E2AtanH5_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 5 1 = q11EdgeS000G019082E2AtanH5 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-8608070449523971914601 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH6)) = q11EdgeS000G019082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E2AtanDown ^ 2) 5 0 q11EdgeS000G019082E2AtanH6 q11EdgeS000G019082E2AtanH5 q11EdgeS000G019082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_121c9e52fa508f7c : q11EdgeS000G019082E2AtanH4 = N3.frac (13220711381715205174536527) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanH4_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 4 2 = q11EdgeS000G019082E2AtanH4 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH4 = N3.frac (13220711381715205174536527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_121c9e52fa508f7c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-8608070449523971914601 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-8608070449523971914601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH5) = N3.frac (-8608070449523971914601) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-8608070449523971914601 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13220711381715205174536527 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH5)) = N3.frac (13220711381715205174536527) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13220711381715205174536527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13220711381715205174536527 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH5)) = q11EdgeS000G019082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E2AtanDown ^ 2) 4 1 q11EdgeS000G019082E2AtanH5 q11EdgeS000G019082E2AtanH4 q11EdgeS000G019082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_671359cd6d8f13fc : q11EdgeS000G019082E2AtanH3 = N3.frac (143892028390992993615801048244143176459962327839535) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanH3_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 3 3 = q11EdgeS000G019082E2AtanH3 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH3 = N3.frac (143892028390992993615801048244143176459962327839535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_671359cd6d8f13fc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E2AtanH4 = N3.frac (13220711381715205174536527) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_121c9e52fa508f7c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-8608070449523971914601 : Int) * (13220711381715205174536527 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-113804814966627898051964313538406069424999130727 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH4) = N3.frac (-113804814966627898051964313538406069424999130727) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-113804814966627898051964313538406069424999130727 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143892028390992993615801048244143176459962327839535 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH4)) = N3.frac (143892028390992993615801048244143176459962327839535) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143892028390992993615801048244143176459962327839535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143892028390992993615801048244143176459962327839535 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH4)) = q11EdgeS000G019082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E2AtanDown ^ 2) 3 2 q11EdgeS000G019082E2AtanH4 q11EdgeS000G019082E2AtanH3 q11EdgeS000G019082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bdf42fff3e78d143 : q11EdgeS000G019082E2AtanH2 = N3.frac (1218231852303847484462614804459132131170122437457887700469574952506527752093) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanH2_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 2 4 = q11EdgeS000G019082E2AtanH2 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH2 = N3.frac (1218231852303847484462614804459132131170122437457887700469574952506527752093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf42fff3e78d143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E2AtanH3 = N3.frac (143892028390992993615801048244143176459962327839535) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_671359cd6d8f13fc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-8608070449523971914601 : Int) * (143892028390992993615801048244143176459962327839535 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1238632717514571187722072711142080059664780615383247501739628997851550535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH3) = N3.frac (-1238632717514571187722072711142080059664780615383247501739628997851550535) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1238632717514571187722072711142080059664780615383247501739628997851550535 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218231852303847484462614804459132131170122437457887700469574952506527752093 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH3)) = N3.frac (1218231852303847484462614804459132131170122437457887700469574952506527752093) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218231852303847484462614804459132131170122437457887700469574952506527752093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218231852303847484462614804459132131170122437457887700469574952506527752093 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH3)) = q11EdgeS000G019082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E2AtanDown ^ 2) 2 3 q11EdgeS000G019082E2AtanH3 q11EdgeS000G019082E2AtanH2 q11EdgeS000G019082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_50e105b0095bf13e : q11EdgeS000G019082E2AtanH1 = N3.frac (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanH1_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 1 5 = q11EdgeS000G019082E2AtanH1 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH1 = N3.frac (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50e105b0095bf13e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E2AtanH2 = N3.frac (1218231852303847484462614804459132131170122437457887700469574952506527752093) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bdf42fff3e78d143
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8608070449523971914601 : Int) * (1218231852303847484462614804459132131170122437457887700469574952506527752093 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-10486625608485601376085190762767142605211141440621140320375109869986312417003670189971709895009893 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH2) = N3.frac (-10486625608485601376085190762767142605211141440621140320375109869986312417003670189971709895009893) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-10486625608485601376085190762767142605211141440621140320375109869986312417003670189971709895009893 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH2)) = N3.frac (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH2)) = q11EdgeS000G019082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E2AtanDown ^ 2) 1 4 q11EdgeS000G019082E2AtanH2 q11EdgeS000G019082E2AtanH1 q11EdgeS000G019082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_256c49b6eace3143 : q11EdgeS000G019082E2AtanH0 = N3.frac (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanH0_exact : hsum (-q11EdgeS000G019082E2AtanDown ^ 2) 0 6 = q11EdgeS000G019082E2AtanH0 := by
  have hBridge1 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge8 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (-8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G019082E2AtanH0 = N3.frac (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_256c49b6eace3143
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G019082E2AtanH1 = N3.frac (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_50e105b0095bf13e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-8608070449523971914601 : Int) * (2456578400880165543790164879863065549760912581881312808968457947164677470859636165086549500516735387 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-21146399939555406695804777002732452723742170218178211619527906683146051747917322853418186229524480767445792842568478685587 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH1) = N3.frac (-21146399939555406695804777002732452723742170218178211619527906683146051747917322853418186229524480767445792842568478685587) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-21146399939555406695804777002732452723742170218178211619527906683146051747917322853418186229524480767445792842568478685587 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH1)) = N3.frac (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G019082E2AtanDown ^ 2)) * q11EdgeS000G019082E2AtanH1)) = q11EdgeS000G019082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G019082E2AtanDown ^ 2) 0 5 q11EdgeS000G019082E2AtanH1 q11EdgeS000G019082E2AtanH0 q11EdgeS000G019082E2AtanH1_exact hBridge33
theorem q11EdgeS000G019082E2AtanP0_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G019082E2AtanP0 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G019082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8795f2888b2743f4 : q11EdgeS000G019082E2AtanP1 = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanP1_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G019082E2AtanP1 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP1 = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8795f2888b2743f4
  have hBridge2 : q11EdgeS000G019082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge10 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (8608070449523971914601 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E2AtanP0 * (q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8608070449523971914601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (8608070449523971914601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E2AtanP0 * (q11EdgeS000G019082E2AtanDown ^ 2)) = q11EdgeS000G019082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2AtanDown ^ 2) 0 q11EdgeS000G019082E2AtanP0 q11EdgeS000G019082E2AtanP1 q11EdgeS000G019082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e29375b9c7548134 : q11EdgeS000G019082E2AtanP2 = N3.frac (74098876863967835909640186018988637636989201) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanP2_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G019082E2AtanP2 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP2 = N3.frac (74098876863967835909640186018988637636989201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e29375b9c7548134
  have hBridge2 : q11EdgeS000G019082E2AtanP1 = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8795f2888b2743f4
  have hBridge3 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge10 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8608070449523971914601 : Int) * (8608070449523971914601 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (74098876863967835909640186018988637636989201 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E2AtanP1 * (q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (74098876863967835909640186018988637636989201) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (74098876863967835909640186018988637636989201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (74098876863967835909640186018988637636989201 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E2AtanP1 * (q11EdgeS000G019082E2AtanDown ^ 2)) = q11EdgeS000G019082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2AtanDown ^ 2) 1 q11EdgeS000G019082E2AtanP1 q11EdgeS000G019082E2AtanP2 q11EdgeS000G019082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_b9e6d68d71b890aa : q11EdgeS000G019082E2AtanP3 = N3.frac (637848352275637051560451689104175813211115199064539089065131223801) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanP3_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G019082E2AtanP3 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP3 = N3.frac (637848352275637051560451689104175813211115199064539089065131223801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9e6d68d71b890aa
  have hBridge2 : q11EdgeS000G019082E2AtanP2 = N3.frac (74098876863967835909640186018988637636989201) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e29375b9c7548134
  have hBridge3 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge10 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (74098876863967835909640186018988637636989201 : Int) * (8608070449523971914601 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (637848352275637051560451689104175813211115199064539089065131223801 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E2AtanP2 * (q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (637848352275637051560451689104175813211115199064539089065131223801) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (637848352275637051560451689104175813211115199064539089065131223801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (637848352275637051560451689104175813211115199064539089065131223801 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E2AtanP2 * (q11EdgeS000G019082E2AtanDown ^ 2)) = q11EdgeS000G019082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2AtanDown ^ 2) 2 q11EdgeS000G019082E2AtanP2 q11EdgeS000G019082E2AtanP3 q11EdgeS000G019082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_3fd09feab74c16ce : q11EdgeS000G019082E2AtanP4 = N3.frac (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanP4_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G019082E2AtanP4 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP4 = N3.frac (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fd09feab74c16ce
  have hBridge2 : q11EdgeS000G019082E2AtanP3 = N3.frac (637848352275637051560451689104175813211115199064539089065131223801) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b9e6d68d71b890aa
  have hBridge3 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge10 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (637848352275637051560451689104175813211115199064539089065131223801 : Int) * (8608070449523971914601 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E2AtanP3 * (q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E2AtanP3 * (q11EdgeS000G019082E2AtanDown ^ 2)) = q11EdgeS000G019082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2AtanDown ^ 2) 3 q11EdgeS000G019082E2AtanP3 q11EdgeS000G019082E2AtanP4 q11EdgeS000G019082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8d4a0d3f8a339831 : q11EdgeS000G019082E2AtanP5 = N3.frac (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanP5_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G019082E2AtanP5 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP5 = N3.frac (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d4a0d3f8a339831
  have hBridge2 : q11EdgeS000G019082E2AtanP4 = N3.frac (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3fd09feab74c16ce
  have hBridge3 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge10 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5490643552501467828553972183262895526435423954794555557055152914571654827173316190618401 : Int) * (8608070449523971914601 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E2AtanP4 * (q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E2AtanP4 * (q11EdgeS000G019082E2AtanDown ^ 2)) = q11EdgeS000G019082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2AtanDown ^ 2) 4 q11EdgeS000G019082E2AtanP4 q11EdgeS000G019082E2AtanP5 q11EdgeS000G019082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_420f4e90f508f8bf : q11EdgeS000G019082E2AtanP6 = N3.frac (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanP6_exact : (q11EdgeS000G019082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G019082E2AtanP6 := by
  have hBridge1 : q11EdgeS000G019082E2AtanP6 = N3.frac (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_420f4e90f508f8bf
  have hBridge2 : q11EdgeS000G019082E2AtanP5 = N3.frac (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8d4a0d3f8a339831
  have hBridge3 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (92779687699 : Int) * (92779687699 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (8608070449523971914601 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G019082E2AtanDown ^ 2) = (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanDown) := pow_two q11EdgeS000G019082E2AtanDown
  have hBridge10 : (q11EdgeS000G019082E2AtanDown ^ 2) = N3.frac (8608070449523971914601) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47263846513157208258695476713303574201411026668363132455158037815941535976819760673394414928988724446151173001 : Int) * (8608070449523971914601 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G019082E2AtanP5 * (q11EdgeS000G019082E2AtanDown ^ 2)) = N3.frac (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G019082E2AtanP5 * (q11EdgeS000G019082E2AtanDown ^ 2)) = q11EdgeS000G019082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G019082E2AtanDown ^ 2) 5 q11EdgeS000G019082E2AtanP5 q11EdgeS000G019082E2AtanP6 q11EdgeS000G019082E2AtanP5_exact hBridge19
def q11EdgeS000G019082E2AtanSeries : QI := ⟨((13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Rat) / (45045 * 2 ^ 520)), ((13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082E2AtanShifted : QI := ⟨((13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Rat) / (45045 * 2 ^ 520)), ((13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G019082E2AtanPositive : QI := ⟨((4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G019082E2AtanValue : QI := ⟨((817274206417 : Rat) / 549755813888), ((408637103209 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_82c78293277407ad : q11EdgeS000G019082E2AtanSeries.lo = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_586b7ac53e8c4f1c : q11EdgeS000G019082E2AtanSeries.hi = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanSeries_exact : atser q11EdgeS000G019082E2AtanRatio = q11EdgeS000G019082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G019082E2AtanRatio q11EdgeS000G019082E2AtanDown q11EdgeS000G019082E2AtanUp q11EdgeS000G019082E2AtanH0 q11EdgeS000G019082E2AtanP6 q11EdgeS000G019082E2AtanSeries
    q11EdgeS000G019082E2AtanDown_exact q11EdgeS000G019082E2AtanUp_exact q11EdgeS000G019082E2AtanH0_exact q11EdgeS000G019082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2AtanDown = N3.frac (92779687699) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G019082E2AtanUp = N3.frac (23194921925) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G019082E2AtanH0 = N3.frac (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_256c49b6eace3143
  have hBridge7 : q11EdgeS000G019082E2AtanP6 = N3.frac (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_420f4e90f508f8bf
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (92779687699 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92779687699 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G019082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (92779687699 : Int) * (8926349427631582856461955153987703691828688401935081260338706763730197958540437416538302962886153105157958698043001585862253 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (828183912187805658651582543261922603014015048140320226606412528500426746888829133369278126568023672788054514068770329608861566972525847 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanH0) = N3.frac (828183912187805658651582543261922603014015048140320226606412528500426746888829133369278126568023672788054514068770329608861566972525847) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (92779687699 : Int) * (406850520500745182251922060734368900489333117308737408927494023735481755806185777897153776427001348991080243501385390891815948887601 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) = N3.frac (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) / (13 : Rat)) = N3.frac (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((828183912187805658651582543261922603014015048140320226606412528500426746888829133369278126568023672788054514068770329608861566972525847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanH0) - ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) / (13 : Rat))) = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((828183912187805658651582543261922603014015048140320226606412528500426746888829133369278126568023672788054514068770329608861566972525847 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (37747464232234735106112166337423257183258334904682788164291350056866890689010096445673304317875653230444133728707410840783722832778967233320099 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13015767892832940212928150550119329720483500528522384391856986381492801592258255459483300892035815771810807594653596805162057253140051092197460271518923731046971 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanH0) + ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) / (13 : Rat))) = N3.frac (13015767892832940212928150550119329720483500528522384391856986381492801592258255459483300892035815771810807594653596805162057253140051092197460271518923731046971) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23194921925 : Int) * 1099511627776 - (92779687699 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G019082E2AtanUp - q11EdgeS000G019082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((13015767892832940212928150550119329720483500528522384391856986381492801592258255459483300892035815771810807594653596805162057253140051092197460271518923731046971 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanH0) + ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G019082E2AtanUp - q11EdgeS000G019082E2AtanDown)) = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G019082E2AtanSeries.lo = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82c78293277407ad
  have hBridge52 : q11EdgeS000G019082E2AtanSeries.hi = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_586b7ac53e8c4f1c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanH0) - ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) / (13 : Rat))) = q11EdgeS000G019082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanH0) + ((q11EdgeS000G019082E2AtanDown * q11EdgeS000G019082E2AtanP6) / (13 : Rat))) + (q11EdgeS000G019082E2AtanUp - q11EdgeS000G019082E2AtanDown)) = q11EdgeS000G019082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9f5000d87346754b : q11EdgeS000G019082E2AtanShifted.lo = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_12e316142b6a8ba8 : q11EdgeS000G019082E2AtanShifted.hi = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanShifted_exact : atanS q11EdgeS000G019082E2AtanReduced = q11EdgeS000G019082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G019082E2AtanReduced q11EdgeS000G019082E2AtanRatio q11EdgeS000G019082E2AtanIndex q11EdgeS000G019082E2AtanSeries q11EdgeS000G019082E2AtanShifted
    q11EdgeS000G019082E2AtanIndex_exact q11EdgeS000G019082E2AtanRatio_exact q11EdgeS000G019082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2AtanSeries.lo = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_82c78293277407ad
  have hBridge5 : q11EdgeS000G019082E2AtanSeries.hi = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_586b7ac53e8c4f1c
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G019082E2AtanSeries.lo) = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G019082E2AtanSeries.hi) = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G019082E2AtanShifted.lo = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f5000d87346754b
  have hBridge17 : q11EdgeS000G019082E2AtanShifted.hi = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12e316142b6a8ba8
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G019082E2AtanSeries.lo) = q11EdgeS000G019082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G019082E2AtanSeries.hi) = q11EdgeS000G019082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G019082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3fee67dae9cca929 : q11EdgeS000G019082E2AtanPositive.lo = N3.frac (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f0a4ba076850a7cf : q11EdgeS000G019082E2AtanPositive.hi = N3.frac (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G019082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G019082E2AtanPositive_exact : atanP q11EdgeS000G019082E2AtanMagnitude = q11EdgeS000G019082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G019082E2AtanMagnitude q11EdgeS000G019082E2AtanReduced q11EdgeS000G019082E2AtanShifted q11EdgeS000G019082E2AtanPositive
    q11EdgeS000G019082E2AtanReduced_exact q11EdgeS000G019082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2AtanMagnitude = N3.frac (126849671016394649801) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (1 : Int) * 10703909412500000000 < (126849671016394649801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 116145761603894649800 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G019082E2AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G019082E2AtanShifted.lo = N3.frac (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9f5000d87346754b
  have hBridge24 : q11EdgeS000G019082E2AtanShifted.hi = N3.frac (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_12e316142b6a8ba8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13015767892973559376377134420181913767699533704764829995193330006983252317504580329458437234394134960223302590494491209274421014468376546261933812330545572024891 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082E2AtanShifted.hi) = N3.frac (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (13015767892832678623001021163405044363170782185350104411596096929770823053202361371930826052067447255811884716376709827315317310782924460998229113275996822760901 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082E2AtanShifted.lo) = N3.frac (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G019082E2AtanPositive.lo = N3.frac (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fee67dae9cca929
  have hBridge46 : q11EdgeS000G019082E2AtanPositive.hi = N3.frac (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0a4ba076850a7cf
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G019082E2AtanShifted.hi) = q11EdgeS000G019082E2AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G019082E2AtanShifted.lo) = q11EdgeS000G019082E2AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G019082E2AtanValue_exact : atanI q11EdgeS000G019082E2AtanArgument = q11EdgeS000G019082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G019082E2AtanArgument q11EdgeS000G019082E2AtanMagnitude q11EdgeS000G019082E2AtanPositive q11EdgeS000G019082E2AtanValue
    q11EdgeS000G019082E2AtanMagnitude_exact q11EdgeS000G019082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2AtanArgument = N3.frac (126849671016394649801) (10703909412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (10703909412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10703909412499999999 rfl
  have hInt7 : (0 : Int) * 10703909412500000000 ≤ (126849671016394649801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126849671016394649801 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G019082E2AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G019082E2AtanPositive.lo = N3.frac (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3fee67dae9cca929
  have hBridge10 : q11EdgeS000G019082E2AtanPositive.hi = N3.frac (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f0a4ba076850a7cf
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1634548412834 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1404478867480583307501443983984899962919979354832757128332675881551369115661337512351866055300310559607869746883079978207169605522251503132368983594210310080112748749737951232 rfl
  have hInt13 : (4384018524735419862977146551115874610062271799435615696495896575980137056983169495990729878764332501115830112542739045218822175671208646211129353251112668317357967985735843057 : Int) * 1099511627776 < ((1634548412834 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1544518731173050903193438613887084113311993464447439940512821311966437821519633794142471970876096495569364066847438889765034220899936647469374686911058528319887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G019082E2AtanPositive.lo) = N3.frac (1634548412834) 1099511627776 := root129_rdn_cert (1634548412834 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1634548412836 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1409964822081461533583676125671775517421516633096446018421970031974715872113832573953079445423736696293151633360998607707453791915545030404654757613004121785878453218101428223 rfl
  have hInt17 : (4384018524738106950115306785248227967206763964489007705797596926931328334386384007362821995388536302205709522745752835979462977759984762074727415745927862253044718259648905999 : Int) * 1099511627776 ≤ (1634548412836 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1539032776572172677111206472200208558810456186183751050423527161543091065067138732541258580752670358884082180369520260264750034506643120197088912892264716614121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G019082E2AtanPositive.hi) = N3.frac (1634548412836) 1099511627776 := root129_rup_cert (1634548412836 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G019082E2AtanValue.lo = N3.frac (817274206417) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G019082E2AtanValue.hi = N3.frac (408637103209) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1634548412834 : Int) * 549755813888 = (817274206417 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G019082E2AtanPositive.lo) = q11EdgeS000G019082E2AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1634548412836 : Int) * 274877906944 = (408637103209 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G019082E2AtanPositive.hi) = q11EdgeS000G019082E2AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G019082E2 : EV := ⟨⟨((-395530486781 : Rat) / 549755813888), ((-791060973553 : Rat) / 1099511627776)⟩, ⟨((-30864592837 : Rat) / 34359738368), ((-1975333941529 : Rat) / 2199023255552)⟩, ⟨((817274206417 : Rat) / 549755813888), ((408637103209 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G019082E2AtU_exact : edge q11EdgeS000G019082E2U q11EdgeS000G019082Y = q11EdgeS000G019082E2 := by
  refine q11Edge082_exact q11EdgeS000G019082E2U q11EdgeS000G019082Y q11EdgeS000G019082E2LogArgument q11EdgeS000G019082E2AtanArgument q11EdgeS000G019082E2LogValue q11EdgeS000G019082E2AtanValue q11EdgeS000G019082E2
    q11EdgeS000G019082E2LogArgument_exact q11EdgeS000G019082E2AtanArgument_exact q11EdgeS000G019082E2LogValue_exact q11EdgeS000G019082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G019082E2U = N3.frac (126849671016394649801) (312569913953867245000) := rfl
  have hBridge5 : q11EdgeS000G019082Y = N3.frac (2140781882500000) (62513982790773449) := rfl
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
  have hInt17 : 0 < (312569913953867245000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 312569913953867244999 rfl
  have hInt18 : (0 : Int) * 312569913953867245000 ≤ (126849671016394649801 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126849671016394649801 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G019082E2U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62513982790773449 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62513982790773448 rfl
  have hInt22 : (0 : Int) * 62513982790773449 ≤ (2140781882500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2140781882500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G019082E2LogValue.lo = N3.frac (-30864592837) (17179869184) := rfl
  have hBridge25 : q11EdgeS000G019082E2LogValue.hi = N3.frac (-1975333941529) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-30864592837 : Int) * (34359738368 : Int) = (-30864592837 : Int) * 2 * 17179869184 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) = N3.frac (-30864592837) (34359738368) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-1975333941529 : Int) * (2199023255552 : Int) = (-1975333941529 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) = N3.frac (-1975333941529) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G019082E2AtanValue.lo = N3.frac (817274206417) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G019082E2AtanValue.hi = N3.frac (408637103209) (274877906944) := rfl
  have hInt38 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-30864592837 : Int) * 1 - (1 : Int) * 34359738368) * (34359738368 : Int) = (-65224331205 : Int) * 34359738368 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) - (1 : Rat)) = N3.frac (-65224331205) (34359738368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2147964093032630192000991232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (126849671016394649801 : Int) * (-65224331205 : Int) * (2147964093032630192000991232000 : Int) = (-1654736991123722724722082268041 : Int) * 312569913953867245000 * 34359738368 := rfl
  have hBridge47 : (q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) - (1 : Rat))) = N3.frac (-1654736991123722724722082268041) (2147964093032630192000991232000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2140781882500000 : Int) * (817274206417 : Int) * (1073982046516315096000495616 : Int) = (54675181691627463750078125 : Int) * 62513982790773449 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.lo) = N3.frac (54675181691627463750078125) (1073982046516315096000495616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2147964093032630192000991232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1073982046516315096000495616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2147964093032630192000991232000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1654736991123722724722082268041 : Int) * 1073982046516315096000495616 + (54675181691627463750078125 : Int) * 2147964093032630192000991232000) * (2147964093032630192000991232000 : Int) = (-1545386627740467797221926018041 : Int) * 2147964093032630192000991232000 * 1073982046516315096000495616 := rfl
  have hBridge57 : ((q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.lo)) = N3.frac (-1545386627740467797221926018041) (2147964093032630192000991232000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-1975333941529 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-4174357197081 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) - (1 : Rat)) = N3.frac (-4174357197081) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (312569913953867245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (126849671016394649801 : Int) * (-4174357197081 : Int) * (687348509770441661440317194240000 : Int) = (-529515837154644134741426934430881 : Int) * 312569913953867245000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) - (1 : Rat))) = N3.frac (-529515837154644134741426934430881) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62513982790773449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2140781882500000 : Int) * (408637103209 : Int) * (536991023258157548000247808 : Int) = (27337590845847181591953125 : Int) * 62513982790773449 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.hi) = N3.frac (27337590845847181591953125) (536991023258157548000247808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (536991023258157548000247808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (687348509770441661440317194240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-529515837154644134741426934430881 : Int) * 536991023258157548000247808 + (27337590845847181591953125 : Int) * 687348509770441661440317194240000) * (687348509770441661440317194240000 : Int) = (-494523720871959742303726934430881 : Int) * 687348509770441661440317194240000 * 536991023258157548000247808 := rfl
  have hBridge77 : ((q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.hi)) = N3.frac (-494523720871959742303726934430881) (687348509770441661440317194240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2147964093032630192000991232000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-791060973562 : Int) * 2147964093032630192000991232000 ≤ (-1545386627740467797221926018041 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425676126630142040839955677184 rfl
  have hInt80 : (-1545386627740467797221926018041 : Int) * 1099511627776 < ((-791060973562 : Int)+1) * 2147964093032630192000991232000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1722287966402488151161035554815 rfl
  have hBridge81 : (rdn ((q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.lo))) = N3.frac (-791060973562) 1099511627776 := root129_rdn_cert (-791060973562 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (687348509770441661440317194240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-791060973553 : Int)-1) * 687348509770441661440317194240000 < (-494523720871959742303726934430881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 123939416026291674547732657209343 rfl
  have hInt84 : (-494523720871959742303726934430881 : Int) * 1099511627776 ≤ (-791060973553 : Int) * 687348509770441661440317194240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 563409093744149986892584537030656 rfl
  have hBridge85 : (rup ((q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.hi))) = N3.frac (-791060973553) 1099511627776 := root129_rup_cert (-791060973553 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G019082E2.g.lo = N3.frac (-395530486781) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-791060973562 : Int) * 549755813888 = (-395530486781 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.lo))) = q11EdgeS000G019082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G019082E2.g.hi = N3.frac (-791060973553) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-791060973553 : Int) * 1099511627776 = (-791060973553 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G019082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS000G019082Y * q11EdgeS000G019082E2AtanValue.hi))) = q11EdgeS000G019082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G019082E2.l.lo = N3.frac (-30864592837) (34359738368) := rfl
  have hInt97 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-30864592837 : Int) * 34359738368 = (-30864592837 : Int) * 34359738368 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.lo) = q11EdgeS000G019082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G019082E2.l.hi = N3.frac (-1975333941529) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-1975333941529 : Int) * 2199023255552 = (-1975333941529 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G019082E2LogValue.hi) = q11EdgeS000G019082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G019082E2.a.lo = N3.frac (817274206417) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (817274206417 : Int) * 549755813888 = (817274206417 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G019082E2AtanValue.lo = q11EdgeS000G019082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G019082E2.a.hi = N3.frac (408637103209) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (408637103209 : Int) * 274877906944 = (408637103209 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G019082E2AtanValue.hi = q11EdgeS000G019082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G019082E2_exact : edge (q11EdgeS000G019082X - 2) q11EdgeS000G019082Y = q11EdgeS000G019082E2 := by
  rw [q11EdgeS000G019082E2U_exact]
  exact q11EdgeS000G019082E2AtU_exact

end Li2Lean.P0.Q11Data
end
