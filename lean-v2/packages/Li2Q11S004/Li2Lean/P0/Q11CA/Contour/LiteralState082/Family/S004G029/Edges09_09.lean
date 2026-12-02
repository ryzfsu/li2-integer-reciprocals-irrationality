/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G029.Coordinates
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
def q11EdgeS004G029082F00U : Rat := ((935109095451106229421 : Rat) / 389284149374231645000)
def q11EdgeS004G029082F00LogArgument : Rat := ((1000261444687076154071620448212431885995241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082F00AtanArgument : Rat := ((311703031817035409807 : Rat) / 118242887637500000000)
theorem q11EdgeS004G029082F00U_exact : q11EdgeS004G029082X + frequencyEdge 0 = q11EdgeS004G029082F00U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 2 + (1 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (935109095451106229421 : Int) * 389284149374231645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G029082X + frequencyEdge 0) = N3.frac (935109095451106229421) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082F00U = N3.frac (935109095451106229421) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (935109095451106229421 : Int) * 389284149374231645000 = (935109095451106229421 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X + frequencyEdge 0) = q11EdgeS004G029082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082F00LogArgument_exact : q11EdgeS004G029082F00U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082F00LogArgument := by
  have hBridge1 : q11EdgeS004G029082F00U = N3.frac (935109095451106229421) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (935109095451106229421 : Int) * (935109095451106229421 : Int) * (151542148954019096045439534119406025000000 : Int) = (874429020395386101088964198212431885995241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082F00U * q11EdgeS004G029082F00U) = N3.frac (874429020395386101088964198212431885995241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00U ^ 2) = (q11EdgeS004G029082F00U * q11EdgeS004G029082F00U) := pow_two q11EdgeS004G029082F00U
  have hBridge8 : (q11EdgeS004G029082F00U ^ 2) = N3.frac (874429020395386101088964198212431885995241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt10 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (70945732582500000 : Int) * (70945732582500000 : Int) * (6061685958160763841817581364776241 : Int) = (5033296971667602119306250000000000 : Int) * 77856829874846329 * 77856829874846329 := rfl
  have hBridge14 : (q11EdgeS004G029082Y * q11EdgeS004G029082Y) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G029082Y ^ 2) = (q11EdgeS004G029082Y * q11EdgeS004G029082Y) := pow_two q11EdgeS004G029082Y
  have hBridge16 : (q11EdgeS004G029082Y ^ 2) = N3.frac (5033296971667602119306250000000000) (6061685958160763841817581364776241) := hBridge15.trans hBridge14
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6061685958160763841817581364776241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((874429020395386101088964198212431885995241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (1000261444687076154071620448212431885995241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082F00U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (1000261444687076154071620448212431885995241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082F00LogArgument = N3.frac (1000261444687076154071620448212431885995241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1000261444687076154071620448212431885995241 : Int) * 151542148954019096045439534119406025000000 = (1000261444687076154071620448212431885995241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082F00U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082F00AtanArgument_exact : q11EdgeS004G029082F00U / q11EdgeS004G029082Y = q11EdgeS004G029082F00AtanArgument := by
  have hBridge1 : q11EdgeS004G029082F00U = N3.frac (935109095451106229421) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (935109095451106229421 : Int) * 77856829874846329 * (118242887637500000000 : Int) = (311703031817035409807 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082F00U / q11EdgeS004G029082Y) = N3.frac (311703031817035409807) (118242887637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082F00AtanArgument = N3.frac (311703031817035409807) (118242887637500000000) := rfl
  have hInt10 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (311703031817035409807 : Int) * 118242887637500000000 = (311703031817035409807 : Int) * 118242887637500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082F00U / q11EdgeS004G029082Y) = q11EdgeS004G029082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082F00LogK : Int := 3
def q11EdgeS004G029082F00LogDown : Rat := ((453586302903 : Rat) / 549755813888)
def q11EdgeS004G029082F00LogUp : Rat := ((907172605807 : Rat) / 1099511627776)
def q11EdgeS004G029082F00LogY : Rat := ((-96169510985 : Rat) / 1003342116791)
theorem q11EdgeS004G029082F00LogK_exact : logRed q11EdgeS004G029082F00LogArgument = q11EdgeS004G029082F00LogK := by
  have hBridge1 : q11EdgeS004G029082F00LogArgument = N3.frac (1000261444687076154071620448212431885995241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-28342139445260498426943908059021946801639 : Int) * 1000261444687076154071620448212431885995241 + (187073692320680042355265664848144665864733 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082F00LogArgument.num = (1000261444687076154071620448212431885995241 : Int) ∧ q11EdgeS004G029082F00LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (-28342139445260498426943908059021946801639) (187073692320680042355265664848144665864733) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1000261444687076154071620448212431885995241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1000261444687076154071620448212431885995241 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1000261444687076154071620448212431885995241 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1212337191632152768363516272955248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1000261444687076154071620448212431885995241 : Int) * 1 * (1212337191632152768363516272955248200000000 : Int) = (1000261444687076154071620448212431885995241 : Int) * 151542148954019096045439534119406025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082F00LogArgument / pow2z (3 : Int)) = N3.frac (1000261444687076154071620448212431885995241) (1212337191632152768363516272955248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1212337191632152768363516272955248200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212337191632152768363516272955248199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1000261444687076154071620448212431885995241 : Int) * 3 ≤ (4 : Int) * 1212337191632152768363516272955248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1848564432467382611239203747183697142014277 rfl
  have hBridge42 : (q11EdgeS004G029082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (1212337191632152768363516272955248200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1212337191632152768363516272955248199999999 rfl
  have hInt45 : (2 : Int) * 1212337191632152768363516272955248200000000 ≤ (1000261444687076154071620448212431885995241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 576109950796922925487828798726799257985723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := rfl
  have he : (Nat.log2 q11EdgeS004G029082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1000261444687076154071620448212431885995241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS004G029082F00LogDown_exact : rdn (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK) = q11EdgeS004G029082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogArgument = N3.frac (1000261444687076154071620448212431885995241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212337191632152768363516272955248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1000261444687076154071620448212431885995241 : Int) * 1 * (1212337191632152768363516272955248200000000 : Int) = (1000261444687076154071620448212431885995241 : Int) * 151542148954019096045439534119406025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK) = N3.frac (1000261444687076154071620448212431885995241) (1212337191632152768363516272955248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1212337191632152768363516272955248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (907172605806 : Int) * 1212337191632152768363516272955248200000000 ≤ (1000261444687076154071620448212431885995241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 992484023553393502400018392662040499414016 rfl
  have hInt18 : (1000261444687076154071620448212431885995241 : Int) * 1099511627776 < ((907172605806 : Int)+1) * 1212337191632152768363516272955248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 219853168078759265963497880293207700585983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK)) = N3.frac (907172605806) 1099511627776 := root129_rdn_cert (907172605806 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F00LogDown = N3.frac (453586302903) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (907172605806 : Int) * 549755813888 = (453586302903 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK)) = q11EdgeS004G029082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F00LogUp_exact : rup (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK) = q11EdgeS004G029082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS004G029082F00LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogArgument = N3.frac (1000261444687076154071620448212431885995241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1212337191632152768363516272955248200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1000261444687076154071620448212431885995241 : Int) * 1 * (1212337191632152768363516272955248200000000 : Int) = (1000261444687076154071620448212431885995241 : Int) * 151542148954019096045439534119406025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK) = N3.frac (1000261444687076154071620448212431885995241) (1212337191632152768363516272955248200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1212337191632152768363516272955248200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((907172605807 : Int)-1) * 1212337191632152768363516272955248200000000 < (1000261444687076154071620448212431885995241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 992484023553393502400018392662040499414015 rfl
  have hInt18 : (1000261444687076154071620448212431885995241 : Int) * 1099511627776 ≤ (907172605807 : Int) * 1212337191632152768363516272955248200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 219853168078759265963497880293207700585984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK)) = N3.frac (907172605807) 1099511627776 := root129_rup_cert (907172605807 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F00LogUp = N3.frac (907172605807) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (907172605807 : Int) * 1099511627776 = (907172605807 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082F00LogArgument / pow2z q11EdgeS004G029082F00LogK)) = q11EdgeS004G029082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F00LogY_exact : logCoordinate q11EdgeS004G029082F00LogDown = q11EdgeS004G029082F00LogY := by
  have hBridge1 : q11EdgeS004G029082F00LogDown = N3.frac (453586302903) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((453586302903 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-96169510985 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082F00LogDown - (1 : Rat)) = N3.frac (-96169510985) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((453586302903 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1003342116791 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082F00LogDown + (1 : Rat)) = N3.frac (1003342116791) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-96169510985 : Int) * 549755813888 * (1003342116791 : Int) = (-96169510985 : Int) * 549755813888 * (1003342116791 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082F00LogDown - (1 : Rat)) / (q11EdgeS004G029082F00LogDown + (1 : Rat))) = N3.frac (-96169510985) (1003342116791) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082F00LogDown = ((q11EdgeS004G029082F00LogDown - (1 : Rat)) / (q11EdgeS004G029082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082F00LogDown = N3.frac (-96169510985) (1003342116791) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt23 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-96169510985 : Int) * 1003342116791 = (-96169510985 : Int) * 1003342116791 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082F00LogDown = q11EdgeS004G029082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082F00LogH0 : Rat := ((102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124 : Rat) / 102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699)
def q11EdgeS004G029082F00LogH1 : Rat := ((34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273 : Rat) / 101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979)
def q11EdgeS004G029082F00LogH2 : Rat := ((101669443484379398780398326600058559171041248268520417470526432547554605984 : Rat) / 505009392723714774899385680172559066603798534250609482903324829947493159295)
def q11EdgeS004G029082F00LogH3 : Rat := ((14436060711233112898305657053733365709256818931577 : Rat) / 100330127872820585484849493610392847559961841718339)
def q11EdgeS004G029082F00LogH4 : Rat := ((11156886610180937846546516 : Rat) / 99662844929337823729630419)
def q11EdgeS004G029082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F00LogP1 : Rat := ((9248574843094035670225 : Rat) / 1006695403326644684137681)
def q11EdgeS004G029082F00LogP2 : Rat := ((85536136628311866516984001006624664951550625 : Rat) / 1013435635078995812978277713236291389494564057761)
def q11EdgeS004G029082F00LogP3 : Rat := ((791087361396059418163652742021600879494474949249662005174892640625 : Rat) / 1020220995401443989695728646813250639603633402526483803845100666560592241)
def q11EdgeS004G029082F00LogP4 : Rat := ((7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625 : Rat) / 1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121)
def q11EdgeS004G029082F00LogP5 : Rat := ((67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625 : Rat) / 1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401)
def q11EdgeS004G029082F00LogP6 : Rat := ((625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625 : Rat) / 1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081)
theorem q11EdgeS004G029082F00LogH6_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 6 0 = q11EdgeS004G029082F00LogH6 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082F00LogH5_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 5 1 = q11EdgeS004G029082F00LogH5 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9248574843094035670225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1006695403326644684137681 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH6)) = q11EdgeS004G029082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 5 0 q11EdgeS004G029082F00LogH6 q11EdgeS004G029082F00LogH5 q11EdgeS004G029082F00LogH6_exact hBridge32
theorem q11EdgeS004G029082F00LogH4_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 4 2 = q11EdgeS004G029082F00LogH4 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH4 = N3.frac (11156886610180937846546516) (99662844929337823729630419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11073649436593091525514491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9248574843094035670225 : Int) * (1 : Int) * (11073649436593091525514491 : Int) = (9248574843094035670225 : Int) * 1006695403326644684137681 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH5) = N3.frac (9248574843094035670225) (11073649436593091525514491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11073649436593091525514491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (99662844929337823729630419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11073649436593091525514491 + (9248574843094035670225 : Int) * 9) * (99662844929337823729630419 : Int) = (11156886610180937846546516 : Int) * 9 * 11073649436593091525514491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH5)) = N3.frac (11156886610180937846546516) (99662844929337823729630419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (99662844929337823729630419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (99662844929337823729630419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11156886610180937846546516 : Int) * 99662844929337823729630419 = (11156886610180937846546516 : Int) * 99662844929337823729630419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH5)) = q11EdgeS004G029082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 4 1 q11EdgeS004G029082F00LogH5 q11EdgeS004G029082F00LogH4 q11EdgeS004G029082F00LogH5_exact hBridge32
theorem q11EdgeS004G029082F00LogH3_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 3 3 = q11EdgeS004G029082F00LogH3 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH3 = N3.frac (14436060711233112898305657053733365709256818931577) (100330127872820585484849493610392847559961841718339) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F00LogH4 = N3.frac (11156886610180937846546516) (99662844929337823729630419) := rfl
  have hInt19 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (99662844929337823729630419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (100330127872820585484849493610392847559961841718339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9248574843094035670225 : Int) * (11156886610180937846546516 : Int) * (100330127872820585484849493610392847559961841718339 : Int) = (103185300830172114755729395105816057833698686100 : Int) * 1006695403326644684137681 * 99662844929337823729630419 := rfl
  have hBridge23 : ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH4) = N3.frac (103185300830172114755729395105816057833698686100) (100330127872820585484849493610392847559961841718339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (100330127872820585484849493610392847559961841718339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100330127872820585484849493610392847559961841718339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 100330127872820585484849493610392847559961841718339 + (103185300830172114755729395105816057833698686100 : Int) * 7) * (100330127872820585484849493610392847559961841718339 : Int) = (14436060711233112898305657053733365709256818931577 : Int) * 7 * 100330127872820585484849493610392847559961841718339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH4)) = N3.frac (14436060711233112898305657053733365709256818931577) (100330127872820585484849493610392847559961841718339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100330127872820585484849493610392847559961841718339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (100330127872820585484849493610392847559961841718339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14436060711233112898305657053733365709256818931577 : Int) * 100330127872820585484849493610392847559961841718339 = (14436060711233112898305657053733365709256818931577 : Int) * 100330127872820585484849493610392847559961841718339 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH4)) = q11EdgeS004G029082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 3 2 q11EdgeS004G029082F00LogH4 q11EdgeS004G029082F00LogH3 q11EdgeS004G029082F00LogH4_exact hBridge32
theorem q11EdgeS004G029082F00LogH2_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 2 4 = q11EdgeS004G029082F00LogH2 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH2 = N3.frac (101669443484379398780398326600058559171041248268520417470526432547554605984) (505009392723714774899385680172559066603798534250609482903324829947493159295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F00LogH3 = N3.frac (14436060711233112898305657053733365709256818931577) (100330127872820585484849493610392847559961841718339) := rfl
  have hInt19 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (100330127872820585484849493610392847559961841718339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101001878544742954979877136034511813320759706850121896580664965989498631859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9248574843094035670225 : Int) * (14436060711233112898305657053733365709256818931577 : Int) * (101001878544742954979877136034511813320759706850121896580664965989498631859 : Int) = (133512987927288760104238113109349170056308283679704177972293311611194825 : Int) * 1006695403326644684137681 * 100330127872820585484849493610392847559961841718339 := rfl
  have hBridge23 : ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH3) = N3.frac (133512987927288760104238113109349170056308283679704177972293311611194825) (101001878544742954979877136034511813320759706850121896580664965989498631859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101001878544742954979877136034511813320759706850121896580664965989498631859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (505009392723714774899385680172559066603798534250609482903324829947493159295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101001878544742954979877136034511813320759706850121896580664965989498631859 + (133512987927288760104238113109349170056308283679704177972293311611194825 : Int) * 5) * (505009392723714774899385680172559066603798534250609482903324829947493159295 : Int) = (101669443484379398780398326600058559171041248268520417470526432547554605984 : Int) * 5 * 101001878544742954979877136034511813320759706850121896580664965989498631859 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH3)) = N3.frac (101669443484379398780398326600058559171041248268520417470526432547554605984) (505009392723714774899385680172559066603798534250609482903324829947493159295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (505009392723714774899385680172559066603798534250609482903324829947493159295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (505009392723714774899385680172559066603798534250609482903324829947493159295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (101669443484379398780398326600058559171041248268520417470526432547554605984 : Int) * 505009392723714774899385680172559066603798534250609482903324829947493159295 = (101669443484379398780398326600058559171041248268520417470526432547554605984 : Int) * 505009392723714774899385680172559066603798534250609482903324829947493159295 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH3)) = q11EdgeS004G029082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 2 3 q11EdgeS004G029082F00LogH3 q11EdgeS004G029082F00LogH2 q11EdgeS004G029082F00LogH3_exact hBridge32
theorem q11EdgeS004G029082F00LogH1_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 1 5 = q11EdgeS004G029082F00LogH1 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH1 = N3.frac (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273) (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F00LogH2 = N3.frac (101669443484379398780398326600058559171041248268520417470526432547554605984) (505009392723714774899385680172559066603798534250609482903324829947493159295) := rfl
  have hInt19 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (505009392723714774899385680172559066603798534250609482903324829947493159295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9248574843094035670225 : Int) * (101669443484379398780398326600058559171041248268520417470526432547554605984 : Int) * (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) = (188059491464200425057462644199019323382084794997490385208363879250357536468117442414098247125280 : Int) * 1006695403326644684137681 * 505009392723714774899385680172559066603798534250609482903324829947493159295 := rfl
  have hBridge23 : ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH2) = N3.frac (188059491464200425057462644199019323382084794997490385208363879250357536468117442414098247125280) (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 + (188059491464200425057462644199019323382084794997490385208363879250357536468117442414098247125280 : Int) * 3) * (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) = (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273 : Int) * 3 * 101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH2)) = N3.frac (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273) (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273 : Int) * 101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 = (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273 : Int) * 101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH2)) = q11EdgeS004G029082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 1 4 q11EdgeS004G029082F00LogH2 q11EdgeS004G029082F00LogH1 q11EdgeS004G029082F00LogH2_exact hBridge32
theorem q11EdgeS004G029082F00LogH0_exact : hsum (q11EdgeS004G029082F00LogY ^ 2) 0 6 = q11EdgeS004G029082F00LogH0 := by
  have hBridge1 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt2 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge6 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge8 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F00LogH0 = N3.frac (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124) (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F00LogH1 = N3.frac (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273) (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979) := rfl
  have hInt19 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9248574843094035670225 : Int) * (34080768444247130194870213437964232677583934687143986828942717017144770915094019202885947810118273 : Int) * (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) = (315198537666777064297660153085803998853229076447889403736881167385371328797176356328424842579503200878964981838074521425 : Int) * 1006695403326644684137681 * 101678126858348789309438252381295640062605549676439489331203059413683240135877705281415548688978979 := rfl
  have hBridge23 : ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH1) = N3.frac (315198537666777064297660153085803998853229076447889403736881167385371328797176356328424842579503200878964981838074521425) (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 + (315198537666777064297660153085803998853229076447889403736881167385371328797176356328424842579503200878964981838074521425 : Int) * 1) * (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) = (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124 : Int) * 1 * 102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH1)) = N3.frac (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124) (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124 : Int) * 102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 = (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124 : Int) * 102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F00LogY ^ 2) * q11EdgeS004G029082F00LogH1)) = q11EdgeS004G029082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 0 5 q11EdgeS004G029082F00LogH1 q11EdgeS004G029082F00LogH0 q11EdgeS004G029082F00LogH1_exact hBridge32
theorem q11EdgeS004G029082F00LogP0_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F00LogP0 := by
  have hBridge1 : q11EdgeS004G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082F00LogP1_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F00LogP1 := by
  have hBridge1 : q11EdgeS004G029082F00LogP1 = N3.frac (9248574843094035670225) (1006695403326644684137681) := rfl
  have hBridge2 : q11EdgeS004G029082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt4 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge8 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge10 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9248574843094035670225 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1 * 1006695403326644684137681 := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogP0 * (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9248574843094035670225 : Int) * 1006695403326644684137681 = (9248574843094035670225 : Int) * 1006695403326644684137681 := rfl
  have hBridge19 : (q11EdgeS004G029082F00LogP0 * (q11EdgeS004G029082F00LogY ^ 2)) = q11EdgeS004G029082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 0 q11EdgeS004G029082F00LogP0 q11EdgeS004G029082F00LogP1 q11EdgeS004G029082F00LogP0_exact hBridge19
theorem q11EdgeS004G029082F00LogP2_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F00LogP2 := by
  have hBridge1 : q11EdgeS004G029082F00LogP2 = N3.frac (85536136628311866516984001006624664951550625) (1013435635078995812978277713236291389494564057761) := rfl
  have hBridge2 : q11EdgeS004G029082F00LogP1 = N3.frac (9248574843094035670225) (1006695403326644684137681) := rfl
  have hBridge3 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt4 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge8 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge10 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge9.trans hBridge8
  have hInt11 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1013435635078995812978277713236291389494564057761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9248574843094035670225 : Int) * (9248574843094035670225 : Int) * (1013435635078995812978277713236291389494564057761 : Int) = (85536136628311866516984001006624664951550625 : Int) * 1006695403326644684137681 * 1006695403326644684137681 := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogP1 * (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (85536136628311866516984001006624664951550625) (1013435635078995812978277713236291389494564057761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1013435635078995812978277713236291389494564057761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1013435635078995812978277713236291389494564057761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (85536136628311866516984001006624664951550625 : Int) * 1013435635078995812978277713236291389494564057761 = (85536136628311866516984001006624664951550625 : Int) * 1013435635078995812978277713236291389494564057761 := rfl
  have hBridge19 : (q11EdgeS004G029082F00LogP1 * (q11EdgeS004G029082F00LogY ^ 2)) = q11EdgeS004G029082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 1 q11EdgeS004G029082F00LogP1 q11EdgeS004G029082F00LogP2 q11EdgeS004G029082F00LogP1_exact hBridge19
theorem q11EdgeS004G029082F00LogP3_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F00LogP3 := by
  have hBridge1 : q11EdgeS004G029082F00LogP3 = N3.frac (791087361396059418163652742021600879494474949249662005174892640625) (1020220995401443989695728646813250639603633402526483803845100666560592241) := rfl
  have hBridge2 : q11EdgeS004G029082F00LogP2 = N3.frac (85536136628311866516984001006624664951550625) (1013435635078995812978277713236291389494564057761) := rfl
  have hBridge3 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt4 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge8 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge10 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge9.trans hBridge8
  have hInt11 : (1013435635078995812978277713236291389494564057761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1020220995401443989695728646813250639603633402526483803845100666560592241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (85536136628311866516984001006624664951550625 : Int) * (9248574843094035670225 : Int) * (1020220995401443989695728646813250639603633402526483803845100666560592241 : Int) = (791087361396059418163652742021600879494474949249662005174892640625 : Int) * 1013435635078995812978277713236291389494564057761 * 1006695403326644684137681 := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogP2 * (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (791087361396059418163652742021600879494474949249662005174892640625) (1020220995401443989695728646813250639603633402526483803845100666560592241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1020220995401443989695728646813250639603633402526483803845100666560592241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1020220995401443989695728646813250639603633402526483803845100666560592241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (791087361396059418163652742021600879494474949249662005174892640625 : Int) * 1020220995401443989695728646813250639603633402526483803845100666560592241 = (791087361396059418163652742021600879494474949249662005174892640625 : Int) * 1020220995401443989695728646813250639603633402526483803845100666560592241 := rfl
  have hBridge19 : (q11EdgeS004G029082F00LogP2 * (q11EdgeS004G029082F00LogY ^ 2)) = q11EdgeS004G029082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 2 q11EdgeS004G029082F00LogP2 q11EdgeS004G029082F00LogP3 q11EdgeS004G029082F00LogP2_exact hBridge19
theorem q11EdgeS004G029082F00LogP4_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F00LogP4 := by
  have hBridge1 : q11EdgeS004G029082F00LogP4 = N3.frac (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625) (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121) := rfl
  have hBridge2 : q11EdgeS004G029082F00LogP3 = N3.frac (791087361396059418163652742021600879494474949249662005174892640625) (1020220995401443989695728646813250639603633402526483803845100666560592241) := rfl
  have hBridge3 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt4 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge8 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge10 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge9.trans hBridge8
  have hInt11 : (1020220995401443989695728646813250639603633402526483803845100666560592241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (791087361396059418163652742021600879494474949249662005174892640625 : Int) * (9248574843094035670225 : Int) * (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 : Int) = (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625 : Int) * 1020220995401443989695728646813250639603633402526483803845100666560592241 * 1006695403326644684137681 := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogP3 * (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625) (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625 : Int) * 1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 = (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625 : Int) * 1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 := rfl
  have hBridge19 : (q11EdgeS004G029082F00LogP3 * (q11EdgeS004G029082F00LogY ^ 2)) = q11EdgeS004G029082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 3 q11EdgeS004G029082F00LogP3 q11EdgeS004G029082F00LogP4 q11EdgeS004G029082F00LogP3_exact hBridge19
theorem q11EdgeS004G029082F00LogP5_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F00LogP5 := by
  have hBridge1 : q11EdgeS004G029082F00LogP5 = N3.frac (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625) (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401) := rfl
  have hBridge2 : q11EdgeS004G029082F00LogP4 = N3.frac (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625) (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121) := rfl
  have hBridge3 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt4 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge8 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge10 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge9.trans hBridge8
  have hInt11 : (1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7316430669297234924396981245909889481009435833254838158350612718821553244678591937890625 : Int) * (9248574843094035670225 : Int) * (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 : Int) = (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625 : Int) * 1027051786447967568782204569508036768309146966428681710416192519330133738746239447287025744333121 * 1006695403326644684137681 := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogP4 * (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625) (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625 : Int) * 1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 = (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625 : Int) * 1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 := rfl
  have hBridge19 : (q11EdgeS004G029082F00LogP4 * (q11EdgeS004G029082F00LogY ^ 2)) = q11EdgeS004G029082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 4 q11EdgeS004G029082F00LogP4 q11EdgeS004G029082F00LogP5 q11EdgeS004G029082F00LogP4_exact hBridge19
theorem q11EdgeS004G029082F00LogP6_exact : (q11EdgeS004G029082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F00LogP6 := by
  have hBridge1 : q11EdgeS004G029082F00LogP6 = N3.frac (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625) (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081) := rfl
  have hBridge2 : q11EdgeS004G029082F00LogP5 = N3.frac (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625) (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401) := rfl
  have hBridge3 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hInt4 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge8 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge10 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge9.trans hBridge8
  have hInt11 : (1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67666556629304064872881038511919947834400086490365838707487177214373254492473243248976727668135701494619140625 : Int) * (9248574843094035670225 : Int) * (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 : Int) = (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625 : Int) * 1033928312395587656563469014286388685479605746934307740682385235292978314702609464145505722094532386242245091284292432401 * 1006695403326644684137681 := rfl
  have hBridge15 : (q11EdgeS004G029082F00LogP5 * (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625) (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625 : Int) * 1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 = (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625 : Int) * 1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 := rfl
  have hBridge19 : (q11EdgeS004G029082F00LogP5 * (q11EdgeS004G029082F00LogY ^ 2)) = q11EdgeS004G029082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00LogY ^ 2) 5 q11EdgeS004G029082F00LogP5 q11EdgeS004G029082F00LogP6 q11EdgeS004G029082F00LogP5_exact hBridge19
def q11EdgeS004G029082F00LogPositive : QI := ⟨((2074946548501 : Rat) / 1099511627776), ((2074946548503 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082F00LogPositive_exact : logPos q11EdgeS004G029082F00LogArgument q11EdgeS004G029082F00LogK = q11EdgeS004G029082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082F00LogArgument q11EdgeS004G029082F00LogK q11EdgeS004G029082F00LogDown q11EdgeS004G029082F00LogUp q11EdgeS004G029082F00LogY q11EdgeS004G029082F00LogH0 q11EdgeS004G029082F00LogP6 q11EdgeS004G029082F00LogPositive
    q11EdgeS004G029082F00LogDown_exact q11EdgeS004G029082F00LogUp_exact q11EdgeS004G029082F00LogY_exact q11EdgeS004G029082F00LogH0_exact q11EdgeS004G029082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F00LogDown = N3.frac (453586302903) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082F00LogUp = N3.frac (907172605807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082F00LogY = N3.frac (-96169510985) (1003342116791) := rfl
  have hBridge7 : q11EdgeS004G029082F00LogH0 = N3.frac (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124) (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699) := rfl
  have hBridge8 : q11EdgeS004G029082F00LogP6 = N3.frac (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625) (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (453586302903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 453586302902 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1003342116791 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003342116790 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-96169510985 : Int) * 1 < (0 : Int) * 1003342116791 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 96169510984 rfl
  have hBridge16 : q11EdgeS004G029082F00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082F00LogY) = N3.frac (96169510985) (1003342116791) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-96169510985) (1003342116791))
  have hInt18 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-96169510985 : Int) * (102674101464829955064081092567438283861334198022944355731293019461390224484355513306733491329938209438861229018983025329124 : Int) * (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) = (-9874118128696968954692203010595057893112127373523712500544331743345985976919843497597220168921894892001795650031688827917723758427140 : Int) * 1003342116791 * 102358902927163177999783432414352479862480968946496466327556138294004853155558336950405066487358706237982264037144950807699 := rfl
  have hBridge22 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0) = N3.frac (-9874118128696968954692203010595057893112127373523712500544331743345985976919843497597220168921894892001795650031688827917723758427140) (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-9874118128696968954692203010595057893112127373523712500544331743345985976919843497597220168921894892001795650031688827917723758427140 : Int) * (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) = (-19748236257393937909384406021190115786224254747047425001088663486691971953839686995194440337843789784003591300063377655835447516854280 : Int) * 1 * 102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) = N3.frac (-19748236257393937909384406021190115786224254747047425001088663486691971953839686995194440337843789784003591300063377655835447516854280) (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1044329524659076607047540381898578363964659818636061315010259999477802708447046141658247551163412507727114290842275360790818624402974148023800232486840442071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (96169510985 : Int) * (625819213360579520985422090328695233054267398857976507180581062578238103946071707852619962650778884684992525916951341994785400390625 : Int) * (1044329524659076607047540381898578363964659818636061315010259999477802708447046141658247551163412507727114290842275360790818624402974148023800232486840442071 : Int) = (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * 1003342116791 * 1040850879457913198369449331466460581402215850716774433789731819002128721183236290264832903280549304911466300550773966569102354761328672669402081 := rfl
  have hBridge32 : ((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) = N3.frac (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625) (1044329524659076607047540381898578363964659818636061315010259999477802708447046141658247551163412507727114290842275360790818624402974148023800232486840442071) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1003342116791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-96169510985 : Int) * (-96169510985 : Int) * (1006695403326644684137681 : Int) = (9248574843094035670225 : Int) * 1003342116791 * 1003342116791 := rfl
  have hBridge37 : (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) = N3.frac (9248574843094035670225) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082F00LogY ^ 2) = (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogY) := pow_two q11EdgeS004G029082F00LogY
  have hBridge39 : (q11EdgeS004G029082F00LogY ^ 2) = N3.frac (9248574843094035670225) (1006695403326644684137681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 1006695403326644684137681 - (9248574843094035670225 : Int) * 1) * (1006695403326644684137681 : Int) = (997446828483550648467456 : Int) * 1 * 1006695403326644684137681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2)) = N3.frac (997446828483550648467456) (1006695403326644684137681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1044329524659076607047540381898578363964659818636061315010259999477802708447046141658247551163412507727114290842275360790818624402974148023800232486840442071 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1006695403326644684137681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1034735202744279550966255549339276011683009804325797334459027218706696166177110530805301855627804500309665257179456917772364958745895677114419657342604804096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (997446828483550648467456 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * 1006695403326644684137681 * (1034735202744279550966255549339276011683009804325797334459027218706696166177110530805301855627804500309665257179456917772364958745895677114419657342604804096 : Int) = (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * 1044329524659076607047540381898578363964659818636061315010259999477802708447046141658247551163412507727114290842275360790818624402974148023800232486840442071 * (997446828483550648467456 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))) = N3.frac (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625) (1034735202744279550966255549339276011683009804325797334459027218706696166177110530805301855627804500309665257179456917772364958745895677114419657342604804096) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (1034735202744279550966255549339276011683009804325797334459027218706696166177110530805301855627804500309665257179456917772364958745895677114419657342604804096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * (517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 : Int) = (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * 1 * 1034735202744279550966255549339276011683009804325797334459027218706696166177110530805301855627804500309665257179456917772364958745895677114419657342604804096 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2)))) = N3.frac (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625) (517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS004G029082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082F00LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G029082F00LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082F00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((907172605807 : Int) * 549755813888 - (453586302903 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS004G029082F00LogUp - q11EdgeS004G029082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (907172605806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (453586302903 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (907172605806 : Int) = (1 : Int) * 1099511627776 * (453586302903 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082F00LogUp - q11EdgeS004G029082F00LogDown) / q11EdgeS004G029082F00LogDown) = N3.frac (1) (907172605806) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-19748236257393937909384406021190115786224254747047425001088663486691971953839686995194440337843789784003591300063377655835447516854280 : Int) * 517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 - (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * 102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909) * (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) = (-3282969270515560656430524211228495533050925347371640849309429387523343881484435079008332270479389983949969930574833382507720883419154710519549761531553400905 : Int) * 102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 * 517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) = N3.frac (-3282969270515560656430524211228495533050925347371640849309429387523343881484435079008332270479389983949969930574833382507720883419154710519549761531553400905) (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-3282969270515560656430524211228495533050925347371640849309429387523343881484435079008332270479389983949969930574833382507720883419154710519549761531553400905 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584) * (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 : Int) = (15363506439064176904419215301348727865766930912623886344344323167827840187321485141099042699281126028738116415166313041924800743083544604035611811002633428407190898976863267 : Int) * 17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogK : Rat) * L2.lo)) = N3.frac (15363506439064176904419215301348727865766930912623886344344323167827840187321485141099042699281126028738116415166313041924800743083544604035611811002633428407190898976863267) (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-19748236257393937909384406021190115786224254747047425001088663486691971953839686995194440337843789784003591300063377655835447516854280 : Int) * 517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 + (60184727713904311009373587740727118475929503715599548162174821876300841759387314955930246259174369669519436985813149281678006375583834228515625 : Int) * 102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909) * (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) = (-3282969270511588464401406526701876876260037357552229502064199817344640343240599223452212707692298587696864422176645099666657215566563962098761228472471369655 : Int) * 102700998335344389106973430418188100954821855963730501748291629769792364869925017803307050994317579159340261003743688395494279839973909 * 517367601372139775483127774669638005841504902162898667229513609353348083088555265402650927813902250154832628589728458886182479372947838557209828671302402048 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) = N3.frac (-3282969270511588464401406526701876876260037357552229502064199817344640343240599223452212707692298587696864422176645099666657215566563962098761228472471369655) (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (907172605806 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-3282969270511588464401406526701876876260037357552229502064199817344640343240599223452212707692298587696864422176645099666657215566563962098761228472471369655 : Int) * 907172605806 + (1 : Int) * 17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584) * (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) = (-3282969270492768307425754064105117429681389912339331102283069361145532785961375832910268078553635268457747695378682108991577395823627955883603466226144753591 : Int) * 17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 * 907172605806 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogUp - q11EdgeS004G029082F00LogDown) / q11EdgeS004G029082F00LogDown)) = N3.frac (-3282969270492768307425754064105117429681389912339331102283069361145532785961375832910268078553635268457747695378682108991577395823627955883603466226144753591) (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-3282969270492768307425754064105117429681389912339331102283069361145532785961375832910268078553635268457747695378682108991577395823627955883603466226144753591 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584) * (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 : Int) = (15363506439075045143371847032219556466241462603566938593110587612032141098070339345955937026517073488324777123140617048635555098431134989503941412654459563723640909771721693 : Int) * 17073130845280612590943216564098054192769661771375656018573949108660486741922323758287480617858774255109476743461039143244021819307278672387924346152979267584 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogUp - q11EdgeS004G029082F00LogDown) / q11EdgeS004G029082F00LogDown)) + ((q11EdgeS004G029082F00LogK : Rat) * L2.hi)) = N3.frac (15363506439075045143371847032219556466241462603566938593110587612032141098070339345955937026517073488324777123140617048635555098431134989503941412654459563723640909771721693) (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2074946548501 : Int) * 8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 ≤ (15363506439064176904419215301348727865766930912623886344344323167827840187321485141099042699281126028738116415166313041924800743083544604035611811002633428407190898976863267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2259008668341527204051505751031519816854446750567425177587464052386736513937061546138408251726234002058781900285082808340178365209026451714086295042632277623703661751304192 rfl
  have hInt115 : (15363506439064176904419215301348727865766930912623886344344323167827840187321485141099042699281126028738116415166313041924800743083544604035611811002633428407190898976863267 : Int) * 1099511627776 < ((2074946548501 : Int)+1) * 8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5882094525552197519260498607306862042338240175022925936005613182196396583674520140972244966475772459613751489503086643966579475570887771188175604024759722376296338248695807 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogK : Rat) * L2.lo))) = N3.frac (2074946548501) 1099511627776 := root129_rdn_cert (2074946548501 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2074946548503 : Int)-1) * 8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 < (15363506439075045143371847032219556466241462603566938593110587612032141098070339345955937026517073488324777123140617048635555098431134989503941412654459563723640909771721693 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6067660576314446249592605894341443497754894383789780865937210295395585325431526734244757145265518701433830509717262209144055529999488636696836840704432516411263244480544767 rfl
  have hInt119 : (15363506439075045143371847032219556466241462603566938593110587612032141098070339345955937026517073488324777123140617048635555098431134989503941412654459563723640909771721693 : Int) * 1099511627776 ≤ (2074946548503 : Int) * 8141103193893724723312004358338381859192686925590351113593077234583133097611581687110653218202006461672533389788169452306757840779914222902261899067392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2073442617579278473719398463996938361437792541800570247655866939187547772180054952865896072936487760238702880070907243162702310780425586205425058362959483588736755519455232 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogUp - q11EdgeS004G029082F00LogDown) / q11EdgeS004G029082F00LogDown)) + ((q11EdgeS004G029082F00LogK : Rat) * L2.hi))) = N3.frac (2074946548503) 1099511627776 := root129_rup_cert (2074946548503 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082F00LogPositive.lo = N3.frac (2074946548501) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G029082F00LogPositive.hi = N3.frac (2074946548503) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2074946548501 : Int) * 1099511627776 = (2074946548501 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogK : Rat) * L2.lo))) = q11EdgeS004G029082F00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2074946548503 : Int) * 1099511627776 = (2074946548503 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082F00LogY * q11EdgeS004G029082F00LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F00LogY) * q11EdgeS004G029082F00LogP6) / ((1 : Rat) - (q11EdgeS004G029082F00LogY ^ 2))))) + ((q11EdgeS004G029082F00LogUp - q11EdgeS004G029082F00LogDown) / q11EdgeS004G029082F00LogDown)) + ((q11EdgeS004G029082F00LogK : Rat) * L2.hi))) = q11EdgeS004G029082F00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082F00LogValue : QI := ⟨((2074946548501 : Rat) / 1099511627776), ((2074946548503 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082F00LogValue_exact : logI q11EdgeS004G029082F00LogArgument = q11EdgeS004G029082F00LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082F00LogArgument q11EdgeS004G029082F00LogK q11EdgeS004G029082F00LogPositive q11EdgeS004G029082F00LogValue q11EdgeS004G029082F00LogK_exact q11EdgeS004G029082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F00LogArgument = N3.frac (1000261444687076154071620448212431885995241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (1000261444687076154071620448212431885995241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1000261444687076154071620448212431885995240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F00LogPositive.lo = N3.frac (2074946548501) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082F00LogPositive.hi = N3.frac (2074946548503) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082F00LogValue.lo = N3.frac (2074946548501) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082F00LogValue.hi = N3.frac (2074946548503) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2074946548501 : Int) * 1099511627776 = (2074946548501 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082F00LogPositive.lo = q11EdgeS004G029082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2074946548503 : Int) * 1099511627776 = (2074946548503 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082F00LogPositive.hi = q11EdgeS004G029082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082F00AtanMagnitude : Rat := ((311703031817035409807 : Rat) / 118242887637500000000)
def q11EdgeS004G029082F00AtanReduced : Rat := ((118242887637500000000 : Rat) / 311703031817035409807)
def q11EdgeS004G029082F00AtanRatio : Rat := ((-75217256542035409807 : Rat) / 741648951271570819614)
def q11EdgeS004G029082F00AtanDown : Rat := ((-111511312779 : Rat) / 1099511627776)
def q11EdgeS004G029082F00AtanUp : Rat := ((-55755656389 : Rat) / 549755813888)
def q11EdgeS004G029082F00AtanIndex : Nat := 2
theorem q11EdgeS004G029082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082F00AtanArgument = q11EdgeS004G029082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082F00AtanArgument = N3.frac (311703031817035409807) (118242887637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (0 : Int) * 118242887637500000000 ≤ (311703031817035409807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311703031817035409807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082F00AtanMagnitude = N3.frac (311703031817035409807) (118242887637500000000) := rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (311703031817035409807 : Int) * 118242887637500000000 = (311703031817035409807 : Int) * 118242887637500000000 := rfl
  have hBridge11 : q11EdgeS004G029082F00AtanArgument = q11EdgeS004G029082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082F00AtanMagnitude = q11EdgeS004G029082F00AtanReduced := by
  have hBridge1 : q11EdgeS004G029082F00AtanMagnitude = N3.frac (311703031817035409807) (118242887637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (1 : Int) * 118242887637500000000 < (311703031817035409807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193460144179535409806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 118242887637500000000 * (311703031817035409807 : Int) = (118242887637500000000 : Int) * 1 * (311703031817035409807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082F00AtanMagnitude) = N3.frac (118242887637500000000) (311703031817035409807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082F00AtanReduced = N3.frac (118242887637500000000) (311703031817035409807) := rfl
  have hInt14 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118242887637500000000 : Int) * 311703031817035409807 = (118242887637500000000 : Int) * 311703031817035409807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082F00AtanMagnitude) = q11EdgeS004G029082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082F00AtanIndex_exact : atIdx q11EdgeS004G029082F00AtanReduced = q11EdgeS004G029082F00AtanIndex := by
  have hBridge1 : q11EdgeS004G029082F00AtanReduced = N3.frac (118242887637500000000) (311703031817035409807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (311703031817035409807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311703031817035409806 rfl
  have hInt12 : (1 : Int) * 311703031817035409807 ≤ (118242887637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 634240069282964590193 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082F00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (311703031817035409807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311703031817035409806 rfl
  have hInt24 : (3 : Int) * 311703031817035409807 ≤ (118242887637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10834005648893770579 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082F00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (311703031817035409807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 311703031817035409806 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (118242887637500000000 : Int) * 8 < (5 : Int) * 311703031817035409807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 612572057985177049034 rfl
  have hBridge37 : q11EdgeS004G029082F00AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G029082F00AtanIndex]
theorem q11EdgeS004G029082F00AtanRatio_exact : (q11EdgeS004G029082F00AtanReduced - (q11EdgeS004G029082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082F00AtanReduced * ((q11EdgeS004G029082F00AtanIndex : Rat) / 4)) = q11EdgeS004G029082F00AtanRatio := by
  have hBridge1 : q11EdgeS004G029082F00AtanReduced = N3.frac (118242887637500000000) (311703031817035409807) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G029082F00AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082F00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082F00AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (623406063634070819614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((118242887637500000000 : Int) * 2 - (1 : Int) * 311703031817035409807) * (623406063634070819614 : Int) = (-75217256542035409807 : Int) * 311703031817035409807 * 2 := rfl
  have hBridge16 : (q11EdgeS004G029082F00AtanReduced - ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (-75217256542035409807) (623406063634070819614) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118242887637500000000 : Int) * (1 : Int) * (311703031817035409807 : Int) = (59121443818750000000 : Int) * 311703031817035409807 * 2 := rfl
  have hBridge22 : (q11EdgeS004G029082F00AtanReduced * ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (59121443818750000000) (311703031817035409807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 311703031817035409807 + (59121443818750000000 : Int) * 1) * (311703031817035409807 : Int) = (370824475635785409807 : Int) * 1 * 311703031817035409807 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082F00AtanReduced * ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (370824475635785409807) (311703031817035409807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (623406063634070819614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (311703031817035409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (741648951271570819614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (370824475635785409807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-75217256542035409807 : Int) * 311703031817035409807 * (741648951271570819614 : Int) = (-75217256542035409807 : Int) * 623406063634070819614 * (370824475635785409807 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082F00AtanReduced - ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F00AtanReduced * ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-75217256542035409807) (741648951271570819614) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082F00AtanRatio = N3.frac (-75217256542035409807) (741648951271570819614) := rfl
  have hInt35 : (741648951271570819614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (741648951271570819614 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-75217256542035409807 : Int) * 741648951271570819614 = (-75217256542035409807 : Int) * 741648951271570819614 := rfl
  have hBridge38 : ((q11EdgeS004G029082F00AtanReduced - ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F00AtanReduced * ((q11EdgeS004G029082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082F00AtanDown_exact : rdn q11EdgeS004G029082F00AtanRatio = q11EdgeS004G029082F00AtanDown := by
  have hBridge1 : q11EdgeS004G029082F00AtanRatio = N3.frac (-75217256542035409807) (741648951271570819614) := rfl
  have hInt2 : 0 < (741648951271570819614 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-111511312779 : Int) * 741648951271570819614 ≤ (-75217256542035409807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 83125031500338048074 rfl
  have hInt4 : (-75217256542035409807 : Int) * 1099511627776 < ((-111511312779 : Int)+1) * 741648951271570819614 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 658523919771232771539 rfl
  have hBridge5 : (rdn q11EdgeS004G029082F00AtanRatio) = N3.frac (-111511312779) 1099511627776 := root129_rdn_cert (-111511312779 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111511312779 : Int) * 1099511627776 = (-111511312779 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082F00AtanRatio) = q11EdgeS004G029082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082F00AtanUp_exact : rup q11EdgeS004G029082F00AtanRatio = q11EdgeS004G029082F00AtanUp := by
  have hBridge1 : q11EdgeS004G029082F00AtanRatio = N3.frac (-75217256542035409807) (741648951271570819614) := rfl
  have hInt2 : 0 < (741648951271570819614 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-111511312778 : Int)-1) * 741648951271570819614 < (-75217256542035409807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83125031500338048073 rfl
  have hInt4 : (-75217256542035409807 : Int) * 1099511627776 ≤ (-111511312778 : Int) * 741648951271570819614 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 658523919771232771540 rfl
  have hBridge5 : (rup q11EdgeS004G029082F00AtanRatio) = N3.frac (-111511312778) 1099511627776 := root129_rup_cert (-111511312778 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F00AtanUp = N3.frac (-55755656389) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-111511312778 : Int) * 549755813888 = (-55755656389 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082F00AtanRatio) = q11EdgeS004G029082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082F00AtanH0 : Rat := ((990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077 : Rat) / (385 * 2 ^ 400))
def q11EdgeS004G029082F00AtanH1 : Rat := ((817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS004G029082F00AtanH2 : Rat := ((135055613825495143090908815983541488814345946776511283810337531053359749477 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G029082F00AtanH3 : Rat := ((15948987121736398203316827619412057024259008122455 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G029082F00AtanH4 : Rat := ((13186271059861657203442367 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G029082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F00AtanP1 : Rat := ((12434772877695968702841 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082F00AtanP2 : Rat := ((154623576519883282628140651722448184161471281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082F00AtanP3 : Rat := ((1922709055561791864009307926234830051191936688484940485727644609321 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082F00AtanP4 : Rat := ((23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082F00AtanP5 : Rat := ((297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082F00AtanP6 : Rat := ((3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082F00AtanH6_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 6 0 = q11EdgeS004G029082F00AtanH6 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082F00AtanH5_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 5 1 = q11EdgeS004G029082F00AtanH5 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12434772877695968702841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH6)) = q11EdgeS004G029082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F00AtanDown ^ 2) 5 0 q11EdgeS004G029082F00AtanH6 q11EdgeS004G029082F00AtanH5 q11EdgeS004G029082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_97bd2d45a9c9ed67 : q11EdgeS004G029082F00AtanH4 = N3.frac (13186271059861657203442367) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanH4_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 4 2 = q11EdgeS004G029082F00AtanH4 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH4 = N3.frac (13186271059861657203442367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97bd2d45a9c9ed67
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12434772877695968702841 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-12434772877695968702841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH5) = N3.frac (-12434772877695968702841) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-12434772877695968702841 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13186271059861657203442367 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH5)) = N3.frac (13186271059861657203442367) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13186271059861657203442367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13186271059861657203442367 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH5)) = q11EdgeS004G029082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F00AtanDown ^ 2) 4 1 q11EdgeS004G029082F00AtanH5 q11EdgeS004G029082F00AtanH4 q11EdgeS004G029082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3159c4ce1a11ec42 : q11EdgeS004G029082F00AtanH3 = N3.frac (15948987121736398203316827619412057024259008122455) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanH3_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 3 3 = q11EdgeS004G029082F00AtanH3 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH3 = N3.frac (15948987121736398203316827619412057024259008122455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3159c4ce1a11ec42
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F00AtanH4 = N3.frac (13186271059861657203442367) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_97bd2d45a9c9ed67
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12434772877695968702841 : Int) * (13186271059861657203442367 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-18218698414790556703386505781008027422321407183 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH4) = N3.frac (-18218698414790556703386505781008027422321407183) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-18218698414790556703386505781008027422321407183 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15948987121736398203316827619412057024259008122455 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH4)) = N3.frac (15948987121736398203316827619412057024259008122455) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15948987121736398203316827619412057024259008122455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15948987121736398203316827619412057024259008122455 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH4)) = q11EdgeS004G029082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F00AtanDown ^ 2) 3 2 q11EdgeS004G029082F00AtanH4 q11EdgeS004G029082F00AtanH3 q11EdgeS004G029082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bc87d4c3d584f75f : q11EdgeS004G029082F00AtanH2 = N3.frac (135055613825495143090908815983541488814345946776511283810337531053359749477) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanH2_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 2 4 = q11EdgeS004G029082F00AtanH2 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH2 = N3.frac (135055613825495143090908815983541488814345946776511283810337531053359749477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc87d4c3d584f75f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F00AtanH3 = N3.frac (15948987121736398203316827619412057024259008122455) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3159c4ce1a11ec42
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12434772877695968702841 : Int) * (15948987121736398203316827619412057024259008122455 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-198322032488090057401018314732647380874062656582275193005229289234394655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH3) = N3.frac (-198322032488090057401018314732647380874062656582275193005229289234394655) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-198322032488090057401018314732647380874062656582275193005229289234394655 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135055613825495143090908815983541488814345946776511283810337531053359749477 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH3)) = N3.frac (135055613825495143090908815983541488814345946776511283810337531053359749477) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135055613825495143090908815983541488814345946776511283810337531053359749477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135055613825495143090908815983541488814345946776511283810337531053359749477 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH3)) = q11EdgeS004G029082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F00AtanDown ^ 2) 2 3 q11EdgeS004G029082F00AtanH3 q11EdgeS004G029082F00AtanH2 q11EdgeS004G029082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_6bd3cc84ac28b262 : q11EdgeS004G029082F00AtanH1 = N3.frac (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanH1_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 1 5 = q11EdgeS004G029082F00AtanH1 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH1 = N3.frac (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bd3cc84ac28b262
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F00AtanH2 = N3.frac (135055613825495143090908815983541488814345946776511283810337531053359749477) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bc87d4c3d584f75f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12434772877695968702841 : Int) * (135055613825495143090908815983541488814345946776511283810337531053359749477 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1679385883777847696767591770743851275512704405046874352259108926878343267873699876527428418164157 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH2) = N3.frac (-1679385883777847696767591770743851275512704405046874352259108926878343267873699876527428418164157) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1679385883777847696767591770743851275512704405046874352259108926878343267873699876527428418164157 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH2)) = N3.frac (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH2)) = q11EdgeS004G029082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F00AtanDown ^ 2) 1 4 q11EdgeS004G029082F00AtanH2 q11EdgeS004G029082F00AtanH1 q11EdgeS004G029082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8392b3f70f342744 : q11EdgeS004G029082F00AtanH0 = N3.frac (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanH0_exact : hsum (-q11EdgeS004G029082F00AtanDown ^ 2) 0 6 = q11EdgeS004G029082F00AtanH0 := by
  have hBridge1 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge8 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (-12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F00AtanH0 = N3.frac (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8392b3f70f342744
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F00AtanH1 = N3.frac (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_6bd3cc84ac28b262
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12434772877695968702841 : Int) * (817316851178216838631780581563046010295503127892170693372833692230919564621925512129258118216089289 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3387716471171587728989248393844478314304716927276129320540456069590416947633247275520587779929937033441978249467054656683 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH1) = N3.frac (-3387716471171587728989248393844478314304716927276129320540456069590416947633247275520587779929937033441978249467054656683) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3387716471171587728989248393844478314304716927276129320540456069590416947633247275520587779929937033441978249467054656683 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH1)) = N3.frac (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F00AtanDown ^ 2)) * q11EdgeS004G029082F00AtanH1)) = q11EdgeS004G029082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F00AtanDown ^ 2) 0 5 q11EdgeS004G029082F00AtanH1 q11EdgeS004G029082F00AtanH0 q11EdgeS004G029082F00AtanH1_exact hBridge33
theorem q11EdgeS004G029082F00AtanP0_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F00AtanP0 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c412ec83d7cee6c1 : q11EdgeS004G029082F00AtanP1 = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanP1_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F00AtanP1 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP1 = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c412ec83d7cee6c1
  have hBridge2 : q11EdgeS004G029082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge10 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12434772877695968702841 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00AtanP0 * (q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12434772877695968702841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (12434772877695968702841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F00AtanP0 * (q11EdgeS004G029082F00AtanDown ^ 2)) = q11EdgeS004G029082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00AtanDown ^ 2) 0 q11EdgeS004G029082F00AtanP0 q11EdgeS004G029082F00AtanP1 q11EdgeS004G029082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e7470bdbaec330ea : q11EdgeS004G029082F00AtanP2 = N3.frac (154623576519883282628140651722448184161471281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanP2_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F00AtanP2 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP2 = N3.frac (154623576519883282628140651722448184161471281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7470bdbaec330ea
  have hBridge2 : q11EdgeS004G029082F00AtanP1 = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c412ec83d7cee6c1
  have hBridge3 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge10 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12434772877695968702841 : Int) * (12434772877695968702841 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (154623576519883282628140651722448184161471281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00AtanP1 * (q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (154623576519883282628140651722448184161471281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (154623576519883282628140651722448184161471281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (154623576519883282628140651722448184161471281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F00AtanP1 * (q11EdgeS004G029082F00AtanDown ^ 2)) = q11EdgeS004G029082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00AtanDown ^ 2) 1 q11EdgeS004G029082F00AtanP1 q11EdgeS004G029082F00AtanP2 q11EdgeS004G029082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_c75e8757340c4d54 : q11EdgeS004G029082F00AtanP3 = N3.frac (1922709055561791864009307926234830051191936688484940485727644609321) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanP3_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F00AtanP3 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP3 = N3.frac (1922709055561791864009307926234830051191936688484940485727644609321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c75e8757340c4d54
  have hBridge2 : q11EdgeS004G029082F00AtanP2 = N3.frac (154623576519883282628140651722448184161471281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e7470bdbaec330ea
  have hBridge3 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge10 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (154623576519883282628140651722448184161471281 : Int) * (12434772877695968702841 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1922709055561791864009307926234830051191936688484940485727644609321 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00AtanP2 * (q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (1922709055561791864009307926234830051191936688484940485727644609321) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1922709055561791864009307926234830051191936688484940485727644609321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1922709055561791864009307926234830051191936688484940485727644609321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F00AtanP2 * (q11EdgeS004G029082F00AtanDown ^ 2)) = q11EdgeS004G029082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00AtanDown ^ 2) 2 q11EdgeS004G029082F00AtanP2 q11EdgeS004G029082F00AtanP3 q11EdgeS004G029082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bcc5a62c05e53424 : q11EdgeS004G029082F00AtanP4 = N3.frac (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanP4_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F00AtanP4 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP4 = N3.frac (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcc5a62c05e53424
  have hBridge2 : q11EdgeS004G029082F00AtanP3 = N3.frac (1922709055561791864009307926234830051191936688484940485727644609321) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_c75e8757340c4d54
  have hBridge3 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge10 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1922709055561791864009307926234830051191936688484940485727644609321 : Int) * (12434772877695968702841 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00AtanP3 * (q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F00AtanP3 * (q11EdgeS004G029082F00AtanDown ^ 2)) = q11EdgeS004G029082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00AtanDown ^ 2) 3 q11EdgeS004G029082F00AtanP3 q11EdgeS004G029082F00AtanP4 q11EdgeS004G029082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8a31b8dc07c0d5f5 : q11EdgeS004G029082F00AtanP5 = N3.frac (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanP5_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F00AtanP5 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP5 = N3.frac (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a31b8dc07c0d5f5
  have hBridge2 : q11EdgeS004G029082F00AtanP4 = N3.frac (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bcc5a62c05e53424
  have hBridge3 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge10 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (23908450415800200795442199156802166964237810238955873977888781928494985479280382587780961 : Int) * (12434772877695968702841 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00AtanP4 * (q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F00AtanP4 * (q11EdgeS004G029082F00AtanDown ^ 2)) = q11EdgeS004G029082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00AtanDown ^ 2) 4 q11EdgeS004G029082F00AtanP4 q11EdgeS004G029082F00AtanP5 q11EdgeS004G029082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_cde5ada4756b7625 : q11EdgeS004G029082F00AtanP6 = N3.frac (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanP6_exact : (q11EdgeS004G029082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F00AtanP6 := by
  have hBridge1 : q11EdgeS004G029082F00AtanP6 = N3.frac (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cde5ada4756b7625
  have hBridge2 : q11EdgeS004G029082F00AtanP5 = N3.frac (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8a31b8dc07c0d5f5
  have hBridge3 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-111511312779 : Int) * (-111511312779 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (12434772877695968702841 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F00AtanDown ^ 2) = (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanDown) := pow_two q11EdgeS004G029082F00AtanDown
  have hBridge10 : (q11EdgeS004G029082F00AtanDown ^ 2) = N3.frac (12434772877695968702841) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (297296150778131242325141316134867099553881739840999882168333951105645921142804724340109664011550915243806410201 : Int) * (12434772877695968702841 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F00AtanP5 * (q11EdgeS004G029082F00AtanDown ^ 2)) = N3.frac (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F00AtanP5 * (q11EdgeS004G029082F00AtanDown ^ 2)) = q11EdgeS004G029082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F00AtanDown ^ 2) 5 q11EdgeS004G029082F00AtanP5 q11EdgeS004G029082F00AtanP6 q11EdgeS004G029082F00AtanP5_exact hBridge19
def q11EdgeS004G029082F00AtanSeries : QI := ⟨((-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619 : Rat) / (5005 * 2 ^ 520)), ((-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS004G029082F00AtanShifted : QI := ⟨((594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357 : Rat) / (477313995361328125 * 2 ^ 520)), ((118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS004G029082F00AtanPositive : QI := ⟨((395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489 : Rat) / (95462799072265625 * 2 ^ 520)), ((1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323 : Rat) / (477313995361328125 * 2 ^ 520))⟩
def q11EdgeS004G029082F00AtanValue : QI := ⟨((166056777025 : Rat) / 137438953472), ((664227108101 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_498f85990c43dfa9 : q11EdgeS004G029082F00AtanSeries.lo = N3.frac (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aee80f1bd8d86739 : q11EdgeS004G029082F00AtanSeries.hi = N3.frac (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanSeries_exact : atser q11EdgeS004G029082F00AtanRatio = q11EdgeS004G029082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082F00AtanRatio q11EdgeS004G029082F00AtanDown q11EdgeS004G029082F00AtanUp q11EdgeS004G029082F00AtanH0 q11EdgeS004G029082F00AtanP6 q11EdgeS004G029082F00AtanSeries
    q11EdgeS004G029082F00AtanDown_exact q11EdgeS004G029082F00AtanUp_exact q11EdgeS004G029082F00AtanH0_exact q11EdgeS004G029082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F00AtanDown = N3.frac (-111511312779) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082F00AtanUp = N3.frac (-55755656389) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082F00AtanH0 = N3.frac (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8392b3f70f342744
  have hBridge7 : q11EdgeS004G029082F00AtanP6 = N3.frac (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_cde5ada4756b7625
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-111511312779 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 111511312778 rfl
  have hBridge11 : q11EdgeS004G029082F00AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-111511312779 : Int) * (990778486592288219288539632827315093302632013311974923119263396198558917528850612656892873232923128069380742960040730293077 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (-110483009713096909470401283846344549464057366540370127358156658893583303041619326424348557397372487854607790441056504174290889685330983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanH0) = N3.frac (-110483009713096909470401283846344549464057366540370127358156658893583303041619326424348557397372487854607790441056504174290889685330983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082F00AtanDown) = N3.frac (111511312779) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-111511312779) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (111511312779 : Int) * (3696810112339317633227660006577012322084666417728878711610451881067859288149325739421057753575969038148017222728989198843910720081041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) = N3.frac (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) / (13 : Rat)) = N3.frac (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt33 : ((-110483009713096909470401283846344549464057366540370127358156658893583303041619326424348557397372487854607790441056504174290889685330983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanH0) - (((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) / (13 : Rat))) = N3.frac (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt38 : ((-110483009713096909470401283846344549464057366540370127358156658893583303041619326424348557397372487854607790441056504174290889685330983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (412236148721639775978279598307678418199320326227242464831347638515286965604779750586537021538032989150943331422411222502795953506508079178922939 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1736354919921498615112297981129683314231380936524030343628612849816618279508538923800897475413735604624430760112370678869335451237523998291904884449758459931589 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanH0) + (((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) / (13 : Rat))) = N3.frac (-1736354919921498615112297981129683314231380936524030343628612849816618279508538923800897475413735604624430760112370678869335451237523998291904884449758459931589) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-55755656389 : Int) * 1099511627776 - (-111511312779 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G029082F00AtanUp - q11EdgeS004G029082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt48 : ((-1736354919921498615112297981129683314231380936524030343628612849816618279508538923800897475413735604624430760112370678869335451237523998291904884449758459931589 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanH0) + (((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F00AtanUp - q11EdgeS004G029082F00AtanDown)) = N3.frac (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082F00AtanSeries.lo = N3.frac (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_498f85990c43dfa9
  have hBridge53 : q11EdgeS004G029082F00AtanSeries.hi = N3.frac (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee80f1bd8d86739
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt56 : (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanH0) - (((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) / (13 : Rat))) = q11EdgeS004G029082F00AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt60 : (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082F00AtanDown * q11EdgeS004G029082F00AtanH0) + (((-q11EdgeS004G029082F00AtanDown) * q11EdgeS004G029082F00AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F00AtanUp - q11EdgeS004G029082F00AtanDown)) = q11EdgeS004G029082F00AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0b8e0818bfe91147 : q11EdgeS004G029082F00AtanShifted.lo = N3.frac (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcc77ce00df9270d : q11EdgeS004G029082F00AtanShifted.hi = N3.frac (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanShifted_exact : atanS q11EdgeS004G029082F00AtanReduced = q11EdgeS004G029082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082F00AtanReduced q11EdgeS004G029082F00AtanRatio q11EdgeS004G029082F00AtanIndex q11EdgeS004G029082F00AtanSeries q11EdgeS004G029082F00AtanShifted
    q11EdgeS004G029082F00AtanIndex_exact q11EdgeS004G029082F00AtanRatio_exact q11EdgeS004G029082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082F00AtanSeries.lo = N3.frac (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_498f85990c43dfa9
  have hBridge9 : q11EdgeS004G029082F00AtanSeries.hi = N3.frac (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aee80f1bd8d86739
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((463647609000806116214 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1736354919921816036946813643757186589522077848906043820279807826514538417190195694764413155821687238131015045514016905234530707878851151176104895670726230594619 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G029082F00AtanSeries.lo) = N3.frac (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt18 : ((463647609000806116215 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (-1736354919905874263617966440011618420096266139163758609924574669206568198925613938248104548485033472578597982796715745079072811089932281173630046581800477600709 : Int) * 1000000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G029082F00AtanSeries.hi) = N3.frac (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082F00AtanShifted.lo = N3.frac (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b8e0818bfe91147
  have hBridge21 : q11EdgeS004G029082F00AtanShifted.hi = N3.frac (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcc77ce00df9270d
  have hInt22 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G029082F00AtanSeries.lo) = q11EdgeS004G029082F00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt27 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt28 : (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G029082F00AtanSeries.hi) = q11EdgeS004G029082F00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082F00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85f638b0e171446e : q11EdgeS004G029082F00AtanPositive.lo = N3.frac (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2277449226e27e0d : q11EdgeS004G029082F00AtanPositive.hi = N3.frac (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F00AtanPositive_exact : atanP q11EdgeS004G029082F00AtanMagnitude = q11EdgeS004G029082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082F00AtanMagnitude q11EdgeS004G029082F00AtanReduced q11EdgeS004G029082F00AtanShifted q11EdgeS004G029082F00AtanPositive
    q11EdgeS004G029082F00AtanReduced_exact q11EdgeS004G029082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F00AtanMagnitude = N3.frac (311703031817035409807) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (1 : Int) * 118242887637500000000 < (311703031817035409807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 193460144179535409806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082F00AtanShifted.lo = N3.frac (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b8e0818bfe91147
  have hBridge24 : q11EdgeS004G029082F00AtanShifted.hi = N3.frac (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcc77ce00df9270d
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) - (118803401014944545124513559646653737688216550367223656134236336295692083901342146525731402684062350549838833190948939545170542377417476671690933462204504635084648258312076559 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489 : Int) * 100000000000000000000 * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F00AtanShifted.hi) = N3.frac (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) - (594017005073202399642760291682475515582124134006606028160972605632114628638753483814749349202066589802220959604603510994582057131668982512954412979062317725837234506568306357 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) = (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F00AtanShifted.lo) = N3.frac (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082F00AtanPositive.lo = N3.frac (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85f638b0e171446e
  have hBridge46 : q11EdgeS004G029082F00AtanPositive.hi = N3.frac (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2277449226e27e0d
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F00AtanShifted.hi) = q11EdgeS004G029082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) = (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F00AtanShifted.lo) = q11EdgeS004G029082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082F00AtanValue_exact : atanI q11EdgeS004G029082F00AtanArgument = q11EdgeS004G029082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082F00AtanArgument q11EdgeS004G029082F00AtanMagnitude q11EdgeS004G029082F00AtanPositive q11EdgeS004G029082F00AtanValue
    q11EdgeS004G029082F00AtanMagnitude_exact q11EdgeS004G029082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F00AtanArgument = N3.frac (311703031817035409807) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (0 : Int) * 118242887637500000000 ≤ (311703031817035409807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 311703031817035409807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F00AtanPositive.lo = N3.frac (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85f638b0e171446e
  have hBridge10 : q11EdgeS004G029082F00AtanPositive.hi = N3.frac (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323) (((477313995361328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2277449226e27e0d
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1328454216200 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 259728526386429769791092148709763640857726711446566600672251032387347695678643269697729003044153681811870083025923055831085968689734365035430847774788442843786796942925758464 rfl
  have hInt13 : (395893776284177608874885743194799561354659734386819156263269937630366075080540112421126507264824035038753985164558906997278995743909903226244705915098049679215016624624501489 : Int) * 1099511627776 < ((1328454216200 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 67937873463974031397228139942679034279159157362344184755026433559075297341464653246086333197669324318933674055245707276936678690508762809207337836908094756213203057074241535 rfl
  have hBridge14 : (rdn q11EdgeS004G029082F00AtanPositive.lo) = N3.frac (1328454216200) 1099511627776 := root129_rdn_cert (1328454216200 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((1328454216202 : Int)-1) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) < (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1331926734495248894495723172734636474941652704281735748969610310266086693019836762238656680455244118286997156057683417655026508162958460152623853522550799089444454360204443647 rfl
  have hInt17 : (1979468881422408370362427882521051074661965296979919100704980910718398935906339747568200775367868036214338515578981296870935727401997136054424350091956532041777044548406997323 : Int) * 1099511627776 ≤ (1328454216202 : Int) * ((477313995361328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 306405264756770111445878270527576900742776639762818178166777019466028272080702852480420000753870912367021629348160397885086728738257179070567074535931888910555545639795556352 rfl
  have hBridge18 : (rup q11EdgeS004G029082F00AtanPositive.hi) = N3.frac (1328454216202) 1099511627776 := root129_rup_cert (1328454216202 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082F00AtanValue.lo = N3.frac (166056777025) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G029082F00AtanValue.hi = N3.frac (664227108101) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1328454216200 : Int) * 137438953472 = (166056777025 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082F00AtanPositive.lo) = q11EdgeS004G029082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1328454216202 : Int) * 549755813888 = (664227108101 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082F00AtanPositive.hi) = q11EdgeS004G029082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082F00 : EV := ⟨⟨((530753897723 : Rat) / 549755813888), ((1061507795451 : Rat) / 1099511627776)⟩, ⟨((2074946548501 : Rat) / 2199023255552), ((2074946548503 : Rat) / 2199023255552)⟩, ⟨((166056777025 : Rat) / 137438953472), ((664227108101 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G029082F00AtU_exact : edge q11EdgeS004G029082F00U q11EdgeS004G029082Y = q11EdgeS004G029082F00 := by
  refine q11Edge082_exact q11EdgeS004G029082F00U q11EdgeS004G029082Y q11EdgeS004G029082F00LogArgument q11EdgeS004G029082F00AtanArgument q11EdgeS004G029082F00LogValue q11EdgeS004G029082F00AtanValue q11EdgeS004G029082F00
    q11EdgeS004G029082F00LogArgument_exact q11EdgeS004G029082F00AtanArgument_exact q11EdgeS004G029082F00LogValue_exact q11EdgeS004G029082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F00U = N3.frac (935109095451106229421) (389284149374231645000) := rfl
  have hBridge5 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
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
  have hInt17 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (935109095451106229421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 935109095451106229421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082F00LogValue.lo = N3.frac (2074946548501) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082F00LogValue.hi = N3.frac (2074946548503) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2074946548501 : Int) * (2199023255552 : Int) = (2074946548501 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) = N3.frac (2074946548501) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2074946548503 : Int) * (2199023255552 : Int) = (2074946548503 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) = N3.frac (2074946548503) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082F00AtanValue.lo = N3.frac (166056777025) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G029082F00AtanValue.hi = N3.frac (664227108101) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2074946548501 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-124076707051 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) - (1 : Rat)) = N3.frac (-124076707051) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (935109095451106229421 : Int) * (-124076707051 : Int) * (856044897491713935566480343040000 : Int) = (-116025257297012504321750614347471 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) - (1 : Rat))) = N3.frac (-116025257297012504321750614347471) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (334392538082700756080656384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (166056777025 : Int) * (334392538082700756080656384 : Int) = (368156865510233747408203125 : Int) * 77856829874846329 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.lo) = N3.frac (368156865510233747408203125) (334392538082700756080656384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (334392538082700756080656384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-116025257297012504321750614347471 : Int) * 334392538082700756080656384 + (368156865510233747408203125 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (826456318409185889043249385652529 : Int) * 856044897491713935566480343040000 * 334392538082700756080656384 := rfl
  have hBridge57 : ((q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.lo)) = N3.frac (826456318409185889043249385652529) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2074946548503 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-124076707049 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) - (1 : Rat)) = N3.frac (-124076707049) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (935109095451106229421 : Int) * (-124076707049 : Int) * (856044897491713935566480343040000 : Int) = (-116025257295142286130848401888629 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) - (1 : Rat))) = N3.frac (-116025257295142286130848401888629) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (664227108101 : Int) * (1337570152330803024322625536 : Int) = (1472627462043152043776015625 : Int) * 77856829874846329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.hi) = N3.frac (1472627462043152043776015625) (1337570152330803024322625536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-116025257295142286130848401888629 : Int) * 1337570152330803024322625536 + (1472627462043152043776015625 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (826456318412475021885801598111371 : Int) * 856044897491713935566480343040000 * 1337570152330803024322625536 := rfl
  have hBridge77 : ((q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.hi)) = N3.frac (826456318412475021885801598111371) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1061507795446 : Int) * 856044897491713935566480343040000 ≤ (826456318409185889043249385652529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 617816897661815169239910925205504 rfl
  have hInt80 : (826456318409185889043249385652529 : Int) * 1099511627776 < ((1061507795446 : Int)+1) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 238227999829898766326569417834495 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.lo))) = N3.frac (1061507795446) 1099511627776 := root129_rdn_cert (1061507795446 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1061507795451 : Int)-1) * 856044897491713935566480343040000 < (826456318412475021885801598111371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 810077113381044465865544377040895 rfl
  have hInt84 : (826456318412475021885801598111371 : Int) * 1099511627776 ≤ (1061507795451 : Int) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45967784110669469700935965999104 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.hi))) = N3.frac (1061507795451) 1099511627776 := root129_rup_cert (1061507795451 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082F00.g.lo = N3.frac (530753897723) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1061507795446 : Int) * 549755813888 = (530753897723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.lo))) = q11EdgeS004G029082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082F00.g.hi = N3.frac (1061507795451) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1061507795451 : Int) * 1099511627776 = (1061507795451 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F00AtanValue.hi))) = q11EdgeS004G029082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082F00.l.lo = N3.frac (2074946548501) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2074946548501 : Int) * 2199023255552 = (2074946548501 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.lo) = q11EdgeS004G029082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082F00.l.hi = N3.frac (2074946548503) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2074946548503 : Int) * 2199023255552 = (2074946548503 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F00LogValue.hi) = q11EdgeS004G029082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082F00.a.lo = N3.frac (166056777025) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (166056777025 : Int) * 137438953472 = (166056777025 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G029082F00AtanValue.lo = q11EdgeS004G029082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082F00.a.hi = N3.frac (664227108101) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (664227108101 : Int) * 549755813888 = (664227108101 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G029082F00AtanValue.hi = q11EdgeS004G029082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082F00_exact : edge (q11EdgeS004G029082X + frequencyEdge 0) q11EdgeS004G029082Y = q11EdgeS004G029082F00 := by
  rw [q11EdgeS004G029082F00U_exact]
  exact q11EdgeS004G029082F00AtU_exact

end Li2Lean.P0.Q11Data
end
