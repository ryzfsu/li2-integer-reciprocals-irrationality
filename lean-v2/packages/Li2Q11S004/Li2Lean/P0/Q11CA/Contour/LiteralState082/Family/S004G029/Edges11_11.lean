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
def q11EdgeS004G029082F02U : Rat := ((1713677394199569519421 : Rat) / 389284149374231645000)
def q11EdgeS004G029082F02LogArgument : Rat := ((3062522635682316836948907580829928896175241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082F02AtanArgument : Rat := ((1713677394199569519421 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082F02U_exact : q11EdgeS004G029082X + frequencyEdge 2 = q11EdgeS004G029082F02U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 2 + (5 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (1713677394199569519421 : Int) * 389284149374231645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G029082X + frequencyEdge 2) = N3.frac (1713677394199569519421) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082F02U = N3.frac (1713677394199569519421) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1713677394199569519421 : Int) * 389284149374231645000 = (1713677394199569519421 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X + frequencyEdge 2) = q11EdgeS004G029082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082F02LogArgument_exact : q11EdgeS004G029082F02U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082F02LogArgument := by
  have hBridge1 : q11EdgeS004G029082F02U = N3.frac (1713677394199569519421) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1713677394199569519421 : Int) * (1713677394199569519421 : Int) * (151542148954019096045439534119406025000000 : Int) = (2936690211390626783966251330829928896175241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082F02U * q11EdgeS004G029082F02U) = N3.frac (2936690211390626783966251330829928896175241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02U ^ 2) = (q11EdgeS004G029082F02U * q11EdgeS004G029082F02U) := pow_two q11EdgeS004G029082F02U
  have hBridge8 : (q11EdgeS004G029082F02U ^ 2) = N3.frac (2936690211390626783966251330829928896175241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2936690211390626783966251330829928896175241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (3062522635682316836948907580829928896175241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082F02U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (3062522635682316836948907580829928896175241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082F02LogArgument = N3.frac (3062522635682316836948907580829928896175241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3062522635682316836948907580829928896175241 : Int) * 151542148954019096045439534119406025000000 = (3062522635682316836948907580829928896175241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082F02U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082F02AtanArgument_exact : q11EdgeS004G029082F02U / q11EdgeS004G029082Y = q11EdgeS004G029082F02AtanArgument := by
  have hBridge1 : q11EdgeS004G029082F02U = N3.frac (1713677394199569519421) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1713677394199569519421 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (1713677394199569519421 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082F02U / q11EdgeS004G029082Y) = N3.frac (1713677394199569519421) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082F02AtanArgument = N3.frac (1713677394199569519421) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1713677394199569519421 : Int) * 354728662912500000000 = (1713677394199569519421 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082F02U / q11EdgeS004G029082Y) = q11EdgeS004G029082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082F02LogK : Int := 4
def q11EdgeS004G029082F02LogDown : Rat := ((694377618599 : Rat) / 549755813888)
def q11EdgeS004G029082F02LogUp : Rat := ((1388755237199 : Rat) / 1099511627776)
def q11EdgeS004G029082F02LogY : Rat := ((144621804711 : Rat) / 1244133432487)
theorem q11EdgeS004G029082F02LogK_exact : logRed q11EdgeS004G029082F02LogArgument = q11EdgeS004G029082F02LogK := by
  have hBridge1 : q11EdgeS004G029082F02LogArgument = N3.frac (3062522635682316836948907580829928896175241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-34564196502041614440013487550097069581639 : Int) * 3062522635682316836948907580829928896175241 + (698509522943297448218444463447939895616284 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082F02LogArgument.num = (3062522635682316836948907580829928896175241 : Int) ∧ q11EdgeS004G029082F02LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (-34564196502041614440013487550097069581639) (698509522943297448218444463447939895616284) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3062522635682316836948907580829928896175241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3062522635682316836948907580829928896175241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3062522635682316836948907580829928896175241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4849348766528611073454065091820992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3062522635682316836948907580829928896175241 : Int) * 1 * (4849348766528611073454065091820992800000000 : Int) = (3062522635682316836948907580829928896175241 : Int) * 151542148954019096045439534119406025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082F02LogArgument / pow2z (5 : Int)) = N3.frac (3062522635682316836948907580829928896175241) (4849348766528611073454065091820992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4849348766528611073454065091820992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4849348766528611073454065091820992799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3062522635682316836948907580829928896175241 : Int) * 3 ≤ (4 : Int) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10209827159067493782969537624794184511474277 rfl
  have hBridge42 : (q11EdgeS004G029082F02LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (4849348766528611073454065091820992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4849348766528611073454065091820992799999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (3062522635682316836948907580829928896175241 : Int) * 3 < (2 : Int) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 511129626010271636061407441152198911474276 rfl
  have hBridge46 : (q11EdgeS004G029082F02LogArgument / pow2z (5 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G029082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082F02LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3062522635682316836948907580829928896175241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS004G029082F02LogArgument 5 he hBridge42 hBridge46
theorem q11EdgeS004G029082F02LogDown_exact : rdn (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK) = q11EdgeS004G029082F02LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogArgument = N3.frac (3062522635682316836948907580829928896175241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2424674383264305536727032545910496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3062522635682316836948907580829928896175241 : Int) * 1 * (2424674383264305536727032545910496400000000 : Int) = (3062522635682316836948907580829928896175241 : Int) * 151542148954019096045439534119406025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK) = N3.frac (3062522635682316836948907580829928896175241) (2424674383264305536727032545910496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2424674383264305536727032545910496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1388755237198 : Int) * 2424674383264305536727032545910496400000000 ≤ (3062522635682316836948907580829928896175241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1775008628570171668704160792053045259094016 rfl
  have hInt18 : (3062522635682316836948907580829928896175241 : Int) * 1099511627776 < ((1388755237198 : Int)+1) * 2424674383264305536727032545910496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 649665754694133868022871753857451140905983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK)) = N3.frac (1388755237198) 1099511627776 := root129_rdn_cert (1388755237198 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F02LogDown = N3.frac (694377618599) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388755237198 : Int) * 549755813888 = (694377618599 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK)) = q11EdgeS004G029082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F02LogUp_exact : rup (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK) = q11EdgeS004G029082F02LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F02LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G029082F02LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F02LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogArgument = N3.frac (3062522635682316836948907580829928896175241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2424674383264305536727032545910496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3062522635682316836948907580829928896175241 : Int) * 1 * (2424674383264305536727032545910496400000000 : Int) = (3062522635682316836948907580829928896175241 : Int) * 151542148954019096045439534119406025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK) = N3.frac (3062522635682316836948907580829928896175241) (2424674383264305536727032545910496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2424674383264305536727032545910496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1388755237199 : Int)-1) * 2424674383264305536727032545910496400000000 < (3062522635682316836948907580829928896175241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1775008628570171668704160792053045259094015 rfl
  have hInt18 : (3062522635682316836948907580829928896175241 : Int) * 1099511627776 ≤ (1388755237199 : Int) * 2424674383264305536727032545910496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 649665754694133868022871753857451140905984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK)) = N3.frac (1388755237199) 1099511627776 := root129_rup_cert (1388755237199 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F02LogUp = N3.frac (1388755237199) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1388755237199 : Int) * 1099511627776 = (1388755237199 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082F02LogArgument / pow2z q11EdgeS004G029082F02LogK)) = q11EdgeS004G029082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F02LogY_exact : logCoordinate q11EdgeS004G029082F02LogDown = q11EdgeS004G029082F02LogY := by
  have hBridge1 : q11EdgeS004G029082F02LogDown = N3.frac (694377618599) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((694377618599 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (144621804711 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082F02LogDown - (1 : Rat)) = N3.frac (144621804711) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((694377618599 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1244133432487 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082F02LogDown + (1 : Rat)) = N3.frac (1244133432487) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (144621804711 : Int) * 549755813888 * (1244133432487 : Int) = (144621804711 : Int) * 549755813888 * (1244133432487 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082F02LogDown - (1 : Rat)) / (q11EdgeS004G029082F02LogDown + (1 : Rat))) = N3.frac (144621804711) (1244133432487) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082F02LogDown = ((q11EdgeS004G029082F02LogDown - (1 : Rat)) / (q11EdgeS004G029082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082F02LogDown = N3.frac (144621804711) (1244133432487) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt23 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (144621804711 : Int) * 1244133432487 = (144621804711 : Int) * 1244133432487 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082F02LogDown = q11EdgeS004G029082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082F02LogH0 : Rat := ((3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948 : Rat) / 3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865)
def q11EdgeS004G029082F02LogH1 : Rat := ((2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369 : Rat) / 6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755)
def q11EdgeS004G029082F02LogH2 : Rat := ((288342194428813001873728247962697614884302854446796920152409636057579049568 : Rat) / 1427783942564603922305413448332772784428653175544004788976116548971258096465)
def q11EdgeS004G029082F02LogH3 : Rat := ((26634891739027429964319625743257467394850683354455 : Rat) / 184483941080830704277407389365630487573253319329197)
def q11EdgeS004G029082F02LogH4 : Rat := ((17214787173731530053198548 : Rat) / 153238931785356574113511731)
def q11EdgeS004G029082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F02LogP1 : Rat := ((20915466397866621793521 : Rat) / 1547867997831884587005169)
def q11EdgeS004G029082F02LogP2 : Rat := ((437456734640287759612343728960679554757577441 : Rat) / 2395895338712087068537758303449746591860432718561)
def q11EdgeS004G029082F02LogP3 : Rat := ((9149611633889394058544195356509561191899273673391717567284469559761 : Rat) / 3708529720947023174819255709955253985528969287127285166171731296029241809)
def q11EdgeS004G029082F02LogP4 : Rat := ((191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481 : Rat) / 5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721)
def q11EdgeS004G029082F02LogP5 : Rat := ((4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601 : Rat) / 8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849)
def q11EdgeS004G029082F02LogP6 : Rat := ((83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121 : Rat) / 13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481)
theorem q11EdgeS004G029082F02LogH6_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 6 0 = q11EdgeS004G029082F02LogH6 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082F02LogH5_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 5 1 = q11EdgeS004G029082F02LogH5 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20915466397866621793521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1547867997831884587005169 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH6)) = q11EdgeS004G029082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 5 0 q11EdgeS004G029082F02LogH6 q11EdgeS004G029082F02LogH5 q11EdgeS004G029082F02LogH6_exact hBridge32
theorem q11EdgeS004G029082F02LogH4_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 4 2 = q11EdgeS004G029082F02LogH4 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH4 = N3.frac (17214787173731530053198548) (153238931785356574113511731) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17026547976150730457056859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20915466397866621793521 : Int) * (1 : Int) * (17026547976150730457056859 : Int) = (20915466397866621793521 : Int) * 1547867997831884587005169 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH5) = N3.frac (20915466397866621793521) (17026547976150730457056859) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17026547976150730457056859 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (153238931785356574113511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17026547976150730457056859 + (20915466397866621793521 : Int) * 9) * (153238931785356574113511731 : Int) = (17214787173731530053198548 : Int) * 9 * 17026547976150730457056859 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH5)) = N3.frac (17214787173731530053198548) (153238931785356574113511731) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (153238931785356574113511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (153238931785356574113511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17214787173731530053198548 : Int) * 153238931785356574113511731 = (17214787173731530053198548 : Int) * 153238931785356574113511731 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH5)) = q11EdgeS004G029082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 4 1 q11EdgeS004G029082F02LogH5 q11EdgeS004G029082F02LogH4 q11EdgeS004G029082F02LogH5_exact hBridge32
theorem q11EdgeS004G029082F02LogH3_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 3 3 = q11EdgeS004G029082F02LogH3 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH3 = N3.frac (26634891739027429964319625743257467394850683354455) (184483941080830704277407389365630487573253319329197) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F02LogH4 = N3.frac (17214787173731530053198548) (153238931785356574113511731) := rfl
  have hInt19 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (153238931785356574113511731 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26354848725832957753915341337947212510464759904171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20915466397866621793521 : Int) * (17214787173731530053198548 : Int) * (26354848725832957753915341337947212510464759904171 : Int) = (40006144742067458629183486472893554912274778612 : Int) * 1547867997831884587005169 * 153238931785356574113511731 := rfl
  have hBridge23 : ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH4) = N3.frac (40006144742067458629183486472893554912274778612) (26354848725832957753915341337947212510464759904171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26354848725832957753915341337947212510464759904171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (184483941080830704277407389365630487573253319329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26354848725832957753915341337947212510464759904171 + (40006144742067458629183486472893554912274778612 : Int) * 7) * (184483941080830704277407389365630487573253319329197 : Int) = (26634891739027429964319625743257467394850683354455 : Int) * 7 * 26354848725832957753915341337947212510464759904171 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH4)) = N3.frac (26634891739027429964319625743257467394850683354455) (184483941080830704277407389365630487573253319329197) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (184483941080830704277407389365630487573253319329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184483941080830704277407389365630487573253319329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (26634891739027429964319625743257467394850683354455 : Int) * 184483941080830704277407389365630487573253319329197 = (26634891739027429964319625743257467394850683354455 : Int) * 184483941080830704277407389365630487573253319329197 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH4)) = q11EdgeS004G029082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 3 2 q11EdgeS004G029082F02LogH4 q11EdgeS004G029082F02LogH3 q11EdgeS004G029082F02LogH4_exact hBridge32
theorem q11EdgeS004G029082F02LogH2_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 2 4 = q11EdgeS004G029082F02LogH2 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH2 = N3.frac (288342194428813001873728247962697614884302854446796920152409636057579049568) (1427783942564603922305413448332772784428653175544004788976116548971258096465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F02LogH3 = N3.frac (26634891739027429964319625743257467394850683354455) (184483941080830704277407389365630487573253319329197) := rfl
  have hInt19 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184483941080830704277407389365630487573253319329197 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (285556788512920784461082689666554556885730635108800957795223309794251619293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20915466397866621793521 : Int) * (26634891739027429964319625743257467394850683354455 : Int) * (285556788512920784461082689666554556885730635108800957795223309794251619293 : Int) = (557081183178443482529111659228611599714443867599192471437265252665486055 : Int) * 1547867997831884587005169 * 184483941080830704277407389365630487573253319329197 := rfl
  have hBridge23 : ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH3) = N3.frac (557081183178443482529111659228611599714443867599192471437265252665486055) (285556788512920784461082689666554556885730635108800957795223309794251619293) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (285556788512920784461082689666554556885730635108800957795223309794251619293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1427783942564603922305413448332772784428653175544004788976116548971258096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 285556788512920784461082689666554556885730635108800957795223309794251619293 + (557081183178443482529111659228611599714443867599192471437265252665486055 : Int) * 5) * (1427783942564603922305413448332772784428653175544004788976116548971258096465 : Int) = (288342194428813001873728247962697614884302854446796920152409636057579049568 : Int) * 5 * 285556788512920784461082689666554556885730635108800957795223309794251619293 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH3)) = N3.frac (288342194428813001873728247962697614884302854446796920152409636057579049568) (1427783942564603922305413448332772784428653175544004788976116548971258096465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1427783942564603922305413448332772784428653175544004788976116548971258096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1427783942564603922305413448332772784428653175544004788976116548971258096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (288342194428813001873728247962697614884302854446796920152409636057579049568 : Int) * 1427783942564603922305413448332772784428653175544004788976116548971258096465 = (288342194428813001873728247962697614884302854446796920152409636057579049568 : Int) * 1427783942564603922305413448332772784428653175544004788976116548971258096465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH3)) = q11EdgeS004G029082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 2 3 q11EdgeS004G029082F02LogH3 q11EdgeS004G029082F02LogH2 q11EdgeS004G029082F02LogH3_exact hBridge32
theorem q11EdgeS004G029082F02LogH1_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 1 5 = q11EdgeS004G029082F02LogH1 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH1 = N3.frac (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369) (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F02LogH2 = N3.frac (288342194428813001873728247962697614884302854446796920152409636057579049568) (1427783942564603922305413448332772784428653175544004788976116548971258096465) := rfl
  have hInt19 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1427783942564603922305413448332772784428653175544004788976116548971258096465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2210021072513987971710191406452447391294643388690690358497243835962499509304350193494825118055627585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20915466397866621793521 : Int) * (288342194428813001873728247962697614884302854446796920152409636057579049568 : Int) * (2210021072513987971710191406452447391294643388690690358497243835962499509304350193494825118055627585 : Int) = (6030811478662962578970340025216419981405077416269586492361238818757434435880803394057854720248928 : Int) * 1547867997831884587005169 * 1427783942564603922305413448332772784428653175544004788976116548971258096465 := rfl
  have hBridge23 : ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH2) = N3.frac (6030811478662962578970340025216419981405077416269586492361238818757434435880803394057854720248928) (2210021072513987971710191406452447391294643388690690358497243835962499509304350193494825118055627585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2210021072513987971710191406452447391294643388690690358497243835962499509304350193494825118055627585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2210021072513987971710191406452447391294643388690690358497243835962499509304350193494825118055627585 + (6030811478662962578970340025216419981405077416269586492361238818757434435880803394057854720248928 : Int) * 3) * (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 : Int) = (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369 : Int) * 3 * 2210021072513987971710191406452447391294643388690690358497243835962499509304350193494825118055627585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH2)) = N3.frac (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369) (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369 : Int) * 6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 = (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369 : Int) * 6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH2)) = q11EdgeS004G029082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 1 4 q11EdgeS004G029082F02LogH2 q11EdgeS004G029082F02LogH1 q11EdgeS004G029082F02LogH2_exact hBridge32
theorem q11EdgeS004G029082F02LogH0_exact : hsum (q11EdgeS004G029082F02LogY ^ 2) 0 6 = q11EdgeS004G029082F02LogH0 := by
  have hBridge1 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt2 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge6 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge8 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F02LogH0 = N3.frac (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948) (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F02LogH1 = N3.frac (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369) (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755) := rfl
  have hInt19 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (20915466397866621793521 : Int) * (2228113506949976859447102426528096651238858620939499117974327552418771812611992603676998682216374369 : Int) * (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) = (15534011061748332895751605615143020574219648718629636018883576014312129076869331423777549912527335578449428792018918221083 : Int) * 1547867997831884587005169 * 6630063217541963915130574219357342173883930166072071075491731507887498527913050580484475354166882755 := rfl
  have hBridge23 : ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH1) = N3.frac (15534011061748332895751605615143020574219648718629636018883576014312129076869331423777549912527335578449428792018918221083) (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 + (15534011061748332895751605615143020574219648718629636018883576014312129076869331423777549912527335578449428792018918221083 : Int) * 1) * (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) = (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948 : Int) * 1 * 3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH1)) = N3.frac (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948) (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948 : Int) * 3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 = (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948 : Int) * 3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F02LogY ^ 2) * q11EdgeS004G029082F02LogH1)) = q11EdgeS004G029082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 0 5 q11EdgeS004G029082F02LogH1 q11EdgeS004G029082F02LogH0 q11EdgeS004G029082F02LogH1_exact hBridge32
theorem q11EdgeS004G029082F02LogP0_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F02LogP0 := by
  have hBridge1 : q11EdgeS004G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082F02LogP1_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F02LogP1 := by
  have hBridge1 : q11EdgeS004G029082F02LogP1 = N3.frac (20915466397866621793521) (1547867997831884587005169) := rfl
  have hBridge2 : q11EdgeS004G029082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt4 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge8 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge10 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (20915466397866621793521 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1 * 1547867997831884587005169 := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogP0 * (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20915466397866621793521 : Int) * 1547867997831884587005169 = (20915466397866621793521 : Int) * 1547867997831884587005169 := rfl
  have hBridge19 : (q11EdgeS004G029082F02LogP0 * (q11EdgeS004G029082F02LogY ^ 2)) = q11EdgeS004G029082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 0 q11EdgeS004G029082F02LogP0 q11EdgeS004G029082F02LogP1 q11EdgeS004G029082F02LogP0_exact hBridge19
theorem q11EdgeS004G029082F02LogP2_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F02LogP2 := by
  have hBridge1 : q11EdgeS004G029082F02LogP2 = N3.frac (437456734640287759612343728960679554757577441) (2395895338712087068537758303449746591860432718561) := rfl
  have hBridge2 : q11EdgeS004G029082F02LogP1 = N3.frac (20915466397866621793521) (1547867997831884587005169) := rfl
  have hBridge3 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt4 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge8 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge10 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge9.trans hBridge8
  have hInt11 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2395895338712087068537758303449746591860432718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20915466397866621793521 : Int) * (20915466397866621793521 : Int) * (2395895338712087068537758303449746591860432718561 : Int) = (437456734640287759612343728960679554757577441 : Int) * 1547867997831884587005169 * 1547867997831884587005169 := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogP1 * (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (437456734640287759612343728960679554757577441) (2395895338712087068537758303449746591860432718561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2395895338712087068537758303449746591860432718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2395895338712087068537758303449746591860432718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (437456734640287759612343728960679554757577441 : Int) * 2395895338712087068537758303449746591860432718561 = (437456734640287759612343728960679554757577441 : Int) * 2395895338712087068537758303449746591860432718561 := rfl
  have hBridge19 : (q11EdgeS004G029082F02LogP1 * (q11EdgeS004G029082F02LogY ^ 2)) = q11EdgeS004G029082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 1 q11EdgeS004G029082F02LogP1 q11EdgeS004G029082F02LogP2 q11EdgeS004G029082F02LogP1_exact hBridge19
theorem q11EdgeS004G029082F02LogP3_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F02LogP3 := by
  have hBridge1 : q11EdgeS004G029082F02LogP3 = N3.frac (9149611633889394058544195356509561191899273673391717567284469559761) (3708529720947023174819255709955253985528969287127285166171731296029241809) := rfl
  have hBridge2 : q11EdgeS004G029082F02LogP2 = N3.frac (437456734640287759612343728960679554757577441) (2395895338712087068537758303449746591860432718561) := rfl
  have hBridge3 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt4 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge8 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge10 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge9.trans hBridge8
  have hInt11 : (2395895338712087068537758303449746591860432718561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3708529720947023174819255709955253985528969287127285166171731296029241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (437456734640287759612343728960679554757577441 : Int) * (20915466397866621793521 : Int) * (3708529720947023174819255709955253985528969287127285166171731296029241809 : Int) = (9149611633889394058544195356509561191899273673391717567284469559761 : Int) * 2395895338712087068537758303449746591860432718561 * 1547867997831884587005169 := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogP2 * (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (9149611633889394058544195356509561191899273673391717567284469559761) (3708529720947023174819255709955253985528969287127285166171731296029241809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3708529720947023174819255709955253985528969287127285166171731296029241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3708529720947023174819255709955253985528969287127285166171731296029241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9149611633889394058544195356509561191899273673391717567284469559761 : Int) * 3708529720947023174819255709955253985528969287127285166171731296029241809 = (9149611633889394058544195356509561191899273673391717567284469559761 : Int) * 3708529720947023174819255709955253985528969287127285166171731296029241809 := rfl
  have hBridge19 : (q11EdgeS004G029082F02LogP2 * (q11EdgeS004G029082F02LogY ^ 2)) = q11EdgeS004G029082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 2 q11EdgeS004G029082F02LogP2 q11EdgeS004G029082F02LogP3 q11EdgeS004G029082F02LogP2_exact hBridge19
theorem q11EdgeS004G029082F02LogP4_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F02LogP4 := by
  have hBridge1 : q11EdgeS004G029082F02LogP4 = N3.frac (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481) (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721) := rfl
  have hBridge2 : q11EdgeS004G029082F02LogP3 = N3.frac (9149611633889394058544195356509561191899273673391717567284469559761) (3708529720947023174819255709955253985528969287127285166171731296029241809) := rfl
  have hBridge3 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt4 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge8 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge10 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge9.trans hBridge8
  have hInt11 : (3708529720947023174819255709955253985528969287127285166171731296029241809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9149611633889394058544195356509561191899273673391717567284469559761 : Int) * (20915466397866621793521 : Int) * (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 : Int) = (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481 : Int) * 3708529720947023174819255709955253985528969287127285166171731296029241809 * 1547867997831884587005169 := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogP3 * (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481) (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481 : Int) * 5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 = (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481 : Int) * 5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 := rfl
  have hBridge19 : (q11EdgeS004G029082F02LogP3 * (q11EdgeS004G029082F02LogY ^ 2)) = q11EdgeS004G029082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 3 q11EdgeS004G029082F02LogP3 q11EdgeS004G029082F02LogP4 q11EdgeS004G029082F02LogP3_exact hBridge19
theorem q11EdgeS004G029082F02LogP5_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F02LogP5 := by
  have hBridge1 : q11EdgeS004G029082F02LogP5 = N3.frac (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601) (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849) := rfl
  have hBridge2 : q11EdgeS004G029082F02LogP4 = N3.frac (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481) (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721) := rfl
  have hBridge3 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt4 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge8 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge10 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge9.trans hBridge8
  have hInt11 : (5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (191368394682143140690354402622434654172486643047039668803864857870497328854606207112108481 : Int) * (20915466397866621793521 : Int) * (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 : Int) = (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601 : Int) * 5740314474062306420026471185590772444921151658936858074018815158344154569621688814272273033910721 * 1547867997831884587005169 := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogP4 * (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601) (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601 : Int) * 8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 = (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601 : Int) * 8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 := rfl
  have hBridge19 : (q11EdgeS004G029082F02LogP4 * (q11EdgeS004G029082F02LogY ^ 2)) = q11EdgeS004G029082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 4 q11EdgeS004G029082F02LogP4 q11EdgeS004G029082F02LogP5 q11EdgeS004G029082F02LogP4_exact hBridge19
theorem q11EdgeS004G029082F02LogP6_exact : (q11EdgeS004G029082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F02LogP6 := by
  have hBridge1 : q11EdgeS004G029082F02LogP6 = N3.frac (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121) (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481) := rfl
  have hBridge2 : q11EdgeS004G029082F02LogP5 = N3.frac (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601) (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849) := rfl
  have hBridge3 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hInt4 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge8 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge10 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge9.trans hBridge8
  have hInt11 : (8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4002559228588042376475824377367663454178733090372275643883086660668007055241008771405145922023887594720134951601 : Int) * (20915466397866621793521 : Int) * (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 : Int) = (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121 : Int) * 8885249071892209827101730315026201779180592757164352854631631630367206467951790396272310554110284858942867513269511516849 * 1547867997831884587005169 := rfl
  have hBridge15 : (q11EdgeS004G029082F02LogP5 * (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121) (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121 : Int) * 13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 = (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121 : Int) * 13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 := rfl
  have hBridge19 : (q11EdgeS004G029082F02LogP5 * (q11EdgeS004G029082F02LogY ^ 2)) = q11EdgeS004G029082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02LogY ^ 2) 5 q11EdgeS004G029082F02LogP5 q11EdgeS004G029082F02LogP6 q11EdgeS004G029082F02LogP5_exact hBridge19
def q11EdgeS004G029082F02LogPositive : QI := ⟨((3305275383169 : Rat) / 1099511627776), ((1652637691587 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082F02LogPositive_exact : logPos q11EdgeS004G029082F02LogArgument q11EdgeS004G029082F02LogK = q11EdgeS004G029082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082F02LogArgument q11EdgeS004G029082F02LogK q11EdgeS004G029082F02LogDown q11EdgeS004G029082F02LogUp q11EdgeS004G029082F02LogY q11EdgeS004G029082F02LogH0 q11EdgeS004G029082F02LogP6 q11EdgeS004G029082F02LogPositive
    q11EdgeS004G029082F02LogDown_exact q11EdgeS004G029082F02LogUp_exact q11EdgeS004G029082F02LogY_exact q11EdgeS004G029082F02LogH0_exact q11EdgeS004G029082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F02LogDown = N3.frac (694377618599) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082F02LogUp = N3.frac (1388755237199) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082F02LogY = N3.frac (144621804711) (1244133432487) := rfl
  have hBridge7 : q11EdgeS004G029082F02LogH0 = N3.frac (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948) (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865) := rfl
  have hBridge8 : q11EdgeS004G029082F02LogP6 = N3.frac (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121) (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (694377618599 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 694377618598 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1244133432487 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1244133432486 rfl
  have hInt15 : (0 : Int) * 1244133432487 ≤ (144621804711 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 144621804711 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G029082F02LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (144621804711 : Int) * (3436354903740249116329917776900230705558747860226905485052061753705686619238308633988617113244987006271453421400780852207948 : Int) * (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) = (496971847806409511172355689777552432030162975179424649207054004612335990817648486834646961148669082320722668963956516470926008818043028 : Int) * 1244133432487 * 3420820892678500783434166171285087684984528211508275849033178177691374490161439302564839563332459670693003992608761933986865 := rfl
  have hBridge21 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0) = N3.frac (496971847806409511172355689777552432030162975179424649207054004612335990817648486834646961148669082320722668963956516470926008818043028) (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (496971847806409511172355689777552432030162975179424649207054004612335990817648486834646961148669082320722668963956516470926008818043028 : Int) * (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) = (993943695612819022344711379555104864060325950358849298414108009224671981635296973669293922297338164641445337927913032941852017636086056 : Int) * 1 * 4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) = N3.frac (993943695612819022344711379555104864060325950358849298414108009224671981635296973669293922297338164641445337927913032941852017636086056) (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (17110806830492342562218529194025366239258975931408194878519617862836761778355816039203247736850392632174236631103513035885464705582394006192887389744604330247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (144621804711 : Int) * (83715393051004147138545127548462642311491618807202795122932210143916788791557820696864228749356623476947197881057202973404617150377121 : Int) * (17110806830492342562218529194025366239258975931408194878519617862836761778355816039203247736850392632174236631103513035885464705582394006192887389744604330247 : Int) = (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * 1244133432487 * 13753192691147405579588783750942261113155341017555377294105339274097620705903733608075029583899046951111430920789086373061293671514764011393592481 := rfl
  have hBridge31 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) = N3.frac (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031) (17110806830492342562218529194025366239258975931408194878519617862836761778355816039203247736850392632174236631103513035885464705582394006192887389744604330247) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1244133432487 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (144621804711 : Int) * (144621804711 : Int) * (1547867997831884587005169 : Int) = (20915466397866621793521 : Int) * 1244133432487 * 1244133432487 := rfl
  have hBridge36 : (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) = N3.frac (20915466397866621793521) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G029082F02LogY ^ 2) = (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogY) := pow_two q11EdgeS004G029082F02LogY
  have hBridge38 : (q11EdgeS004G029082F02LogY ^ 2) = N3.frac (20915466397866621793521) (1547867997831884587005169) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1547867997831884587005169 - (20915466397866621793521 : Int) * 1) * (1547867997831884587005169 : Int) = (1526952531434017965211648 : Int) * 1 * 1547867997831884587005169 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2)) = N3.frac (1526952531434017965211648) (1547867997831884587005169) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (17110806830492342562218529194025366239258975931408194878519617862836761778355816039203247736850392632174236631103513035885464705582394006192887389744604330247 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1547867997831884587005169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (16879598157785860904323329234903345528548846193750345431546265773615510066229128283523819140164679689459352687258832878478816226685105316688737300555994497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1526952531434017965211648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * 1547867997831884587005169 * (16879598157785860904323329234903345528548846193750345431546265773615510066229128283523819140164679689459352687258832878478816226685105316688737300555994497024 : Int) = (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * 17110806830492342562218529194025366239258975931408194878519617862836761778355816039203247736850392632174236631103513035885464705582394006192887389744604330247 * (1526952531434017965211648 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))) = N3.frac (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031) (16879598157785860904323329234903345528548846193750345431546265773615510066229128283523819140164679689459352687258832878478816226685105316688737300555994497024) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (16879598157785860904323329234903345528548846193750345431546265773615510066229128283523819140164679689459352687258832878478816226685105316688737300555994497024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * (8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 : Int) = (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * 1 * 16879598157785860904323329234903345528548846193750345431546265773615510066229128283523819140164679689459352687258832878478816226685105316688737300555994497024 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2)))) = N3.frac (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031) (8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge60 : (q11EdgeS004G029082F02LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G029082F02LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G029082F02LogK : Rat) = N3.frac (4) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G029082F02LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1388755237199 : Int) * 549755813888 - (694377618599 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G029082F02LogUp - q11EdgeS004G029082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1388755237198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (694377618599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1388755237198 : Int) = (1 : Int) * 1099511627776 * (694377618599 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G029082F02LogUp - q11EdgeS004G029082F02LogDown) / q11EdgeS004G029082F02LogDown) = N3.frac (1) (1388755237198) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((993943695612819022344711379555104864060325950358849298414108009224671981635296973669293922297338164641445337927913032941852017636086056 : Int) * 8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 - (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * 4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255) * (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) = (108407488722111041262548299715680881087479863518870479522561699712760176918638454490258638006233570551718463265371327099188008133983803803003299300530341461887 : Int) * 4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 * 8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) = N3.frac (108407488722111041262548299715680881087479863518870479522561699712760176918638454490258638006233570551718463265371327099188008133983803803003299300530341461887) (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G029082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((108407488722111041262548299715680881087479863518870479522561699712760176918638454490258638006233570551718463265371327099188008133983803803003299300530341461887 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160) * (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 : Int) = (133076909508520492457632778073778691413082431284566790666310117420582854232935051188956087006860251682151580654014562512249822855072846886507011318845566691399437168114454863 : Int) * 464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 * 250000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogK : Rat) * L2.lo)) = N3.frac (133076909508520492457632778073778691413082431284566790666310117420582854232935051188956087006860251682151580654014562512249822855072846886507011318845566691399437168114454863) (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((993943695612819022344711379555104864060325950358849298414108009224671981635296973669293922297338164641445337927913032941852017636086056 : Int) * 8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 + (12107071225126928229921782896974350444651586526248537396442045333125147033246908830286652420271085367377415462412927814639611068307561313264417031 : Int) * 4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255) * (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) = (108407488723442819097312261820972277206147042067782154040449038826368801905282220663915797977565102317948282655782842800053430193594161020517131044989427335297 : Int) * 4255957639131346627043067786271654917356573653272078367464892186557833353777501090268301188807271274443784735341534562602502857222283255 * 8439799078892930452161664617451672764274423096875172715773132886807755033114564141761909570082339844729676343629416439239408113342552658344368650277997248512 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) = N3.frac (108407488723442819097312261820972277206147042067782154040449038826368801905282220663915797977565102317948282655782842800053430193594161020517131044989427335297) (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1388755237198 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((108407488723442819097312261820972277206147042067782154040449038826368801905282220663915797977565102317948282655782842800053430193594161020517131044989427335297 : Int) * 1388755237198 + (1 : Int) * 464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160) * (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) = (108407488723777067305279905315584206537814203222375874115629268677398941925751831179428344084871281928853976852276306498864966766610506884188285586386884313217 : Int) * 464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 * 1388755237198 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogUp - q11EdgeS004G029082F02LogDown) / q11EdgeS004G029082F02LogDown)) = N3.frac (108407488723777067305279905315584206537814203222375874115629268677398941925751831179428344084871281928853976852276306498864966766610506884188285586386884313217) (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G029082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((108407488723777067305279905315584206537814203222375874115629268677398941925751831179428344084871281928853976852276306498864966766610506884188285586386884313217 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160) * (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 : Int) = (133076909508679377082551559487549345152039827402668364858472434891700951824772311046540793521783625427909936146827967946430796616462119070670835025547980673425133074091814577 : Int) * 464188949339111174868891553959842002035093270328134499367522308774426526821301027796905026354528691460132198899617904158167446233840396208940275765289848668160 * 125000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogUp - q11EdgeS004G029082F02LogDown) / q11EdgeS004G029082F02LogDown)) + ((q11EdgeS004G029082F02LogK : Rat) * L2.hi)) = N3.frac (133076909508679377082551559487549345152039827402668364858472434891700951824772311046540793521783625427909936146827967946430796616462119070670835025547980673425133074091814577) (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3305275383169 : Int) * 44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 ≤ (133076909508520492457632778073778691413082431284566790666310117420582854232935051188956087006860251682151580654014562512249822855072846886507011318845566691399437168114454863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26746088485161231204938991689955752370673152377172817206847926123151565115735388470362943345548754676307782770119940933252775860252087307697666664018716123760031092009074688 rfl
  have hInt114 : (133076909508520492457632778073778691413082431284566790666310117420582854232935051188956087006860251682151580654014562512249822855072846886507011318845566691399437168114454863 : Int) * 1099511627776 < ((3305275383169 : Int)+1) * 44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17522419409269995036067054029175908284834247213141523324264964957173230304081680373183449701262224352406606925964835387983591006225916786325110489500899876239968907990925311 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogK : Rat) * L2.lo))) = N3.frac (3305275383169) 1099511627776 := root129_rdn_cert (3305275383169 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3305275383174 : Int)-1) * 44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 < (133076909508679377082551559487549345152039827402668364858472434891700951824772311046540793521783625427909936146827967946430796616462119070670835025547980673425133074091814577 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24367549480464890290220883274136300676928932948337358959939711735263619936929713122808074266696662017588302755947325402171386788224724140275756655635163564105858434834890751 rfl
  have hInt118 : (133076909508679377082551559487549345152039827402668364858472434891700951824772311046540793521783625427909936146827967946430796616462119070670835025547980673425133074091814577 : Int) * 1099511627776 ≤ (3305275383174 : Int) * 44268507894431226241006045719131660655507399590314340531112891080324795419817068843546393046810979028714389696084776321236366866478004094022777153519616000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19900958413966335950785162444995359978578466641976981571173179345061175482887355720738318780114317011126086940137450919064980078253279953747020497884452435894141565165109248 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogUp - q11EdgeS004G029082F02LogDown) / q11EdgeS004G029082F02LogDown)) + ((q11EdgeS004G029082F02LogK : Rat) * L2.hi))) = N3.frac (3305275383174) 1099511627776 := root129_rup_cert (3305275383174 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G029082F02LogPositive.lo = N3.frac (3305275383169) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G029082F02LogPositive.hi = N3.frac (1652637691587) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3305275383169 : Int) * 1099511627776 = (3305275383169 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogK : Rat) * L2.lo))) = q11EdgeS004G029082F02LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3305275383174 : Int) * 549755813888 = (1652637691587 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082F02LogY * q11EdgeS004G029082F02LogP6) / ((1 : Rat) - (q11EdgeS004G029082F02LogY ^ 2))))) + ((q11EdgeS004G029082F02LogUp - q11EdgeS004G029082F02LogDown) / q11EdgeS004G029082F02LogDown)) + ((q11EdgeS004G029082F02LogK : Rat) * L2.hi))) = q11EdgeS004G029082F02LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G029082F02LogValue : QI := ⟨((3305275383169 : Rat) / 1099511627776), ((1652637691587 : Rat) / 549755813888)⟩
theorem q11EdgeS004G029082F02LogValue_exact : logI q11EdgeS004G029082F02LogArgument = q11EdgeS004G029082F02LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082F02LogArgument q11EdgeS004G029082F02LogK q11EdgeS004G029082F02LogPositive q11EdgeS004G029082F02LogValue q11EdgeS004G029082F02LogK_exact q11EdgeS004G029082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F02LogArgument = N3.frac (3062522635682316836948907580829928896175241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (3062522635682316836948907580829928896175241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3062522635682316836948907580829928896175240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F02LogPositive.lo = N3.frac (3305275383169) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082F02LogPositive.hi = N3.frac (1652637691587) (549755813888) := rfl
  have hBridge11 : q11EdgeS004G029082F02LogValue.lo = N3.frac (3305275383169) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082F02LogValue.hi = N3.frac (1652637691587) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3305275383169 : Int) * 1099511627776 = (3305275383169 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082F02LogPositive.lo = q11EdgeS004G029082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1652637691587 : Int) * 549755813888 = (1652637691587 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS004G029082F02LogPositive.hi = q11EdgeS004G029082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082F02AtanMagnitude : Rat := ((1713677394199569519421 : Rat) / 354728662912500000000)
def q11EdgeS004G029082F02AtanReduced : Rat := ((354728662912500000000 : Rat) / 1713677394199569519421)
def q11EdgeS004G029082F02AtanRatio : Rat := ((-294762742549569519421 : Rat) / 7209438239710778077684)
def q11EdgeS004G029082F02AtanDown : Rat := ((-44954274119 : Rat) / 1099511627776)
def q11EdgeS004G029082F02AtanUp : Rat := ((-22477137059 : Rat) / 549755813888)
def q11EdgeS004G029082F02AtanIndex : Nat := 1
theorem q11EdgeS004G029082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082F02AtanArgument = q11EdgeS004G029082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082F02AtanArgument = N3.frac (1713677394199569519421) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (1713677394199569519421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1713677394199569519421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082F02AtanMagnitude = N3.frac (1713677394199569519421) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1713677394199569519421 : Int) * 354728662912500000000 = (1713677394199569519421 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082F02AtanArgument = q11EdgeS004G029082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082F02AtanMagnitude = q11EdgeS004G029082F02AtanReduced := by
  have hBridge1 : q11EdgeS004G029082F02AtanMagnitude = N3.frac (1713677394199569519421) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (1 : Int) * 354728662912500000000 < (1713677394199569519421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358948731287069519420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 354728662912500000000 * (1713677394199569519421 : Int) = (354728662912500000000 : Int) * 1 * (1713677394199569519421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082F02AtanMagnitude) = N3.frac (354728662912500000000) (1713677394199569519421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082F02AtanReduced = N3.frac (354728662912500000000) (1713677394199569519421) := rfl
  have hInt14 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (354728662912500000000 : Int) * 1713677394199569519421 = (354728662912500000000 : Int) * 1713677394199569519421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082F02AtanMagnitude) = q11EdgeS004G029082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082F02AtanIndex_exact : atIdx q11EdgeS004G029082F02AtanReduced = q11EdgeS004G029082F02AtanIndex := by
  have hBridge1 : q11EdgeS004G029082F02AtanReduced = N3.frac (354728662912500000000) (1713677394199569519421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1713677394199569519421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1713677394199569519420 rfl
  have hInt12 : (1 : Int) * 1713677394199569519421 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1124151909100430480579 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082F02AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1713677394199569519421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1713677394199569519420 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (354728662912500000000 : Int) * 8 < (3 : Int) * 1713677394199569519421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2303202879298708558262 rfl
  have hBridge25 : q11EdgeS004G029082F02AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G029082F02AtanIndex]
theorem q11EdgeS004G029082F02AtanRatio_exact : (q11EdgeS004G029082F02AtanReduced - (q11EdgeS004G029082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082F02AtanReduced * ((q11EdgeS004G029082F02AtanIndex : Rat) / 4)) = q11EdgeS004G029082F02AtanRatio := by
  have hBridge1 : q11EdgeS004G029082F02AtanReduced = N3.frac (354728662912500000000) (1713677394199569519421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G029082F02AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082F02AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G029082F02AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6854709576798278077684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((354728662912500000000 : Int) * 4 - (1 : Int) * 1713677394199569519421) * (6854709576798278077684 : Int) = (-294762742549569519421 : Int) * 1713677394199569519421 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082F02AtanReduced - ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (-294762742549569519421) (6854709576798278077684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354728662912500000000 : Int) * (1 : Int) * (1713677394199569519421 : Int) = (88682165728125000000 : Int) * 1713677394199569519421 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082F02AtanReduced * ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (88682165728125000000) (1713677394199569519421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1713677394199569519421 + (88682165728125000000 : Int) * 1) * (1713677394199569519421 : Int) = (1802359559927694519421 : Int) * 1 * 1713677394199569519421 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082F02AtanReduced * ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1802359559927694519421) (1713677394199569519421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6854709576798278077684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1713677394199569519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7209438239710778077684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1802359559927694519421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-294762742549569519421 : Int) * 1713677394199569519421 * (7209438239710778077684 : Int) = (-294762742549569519421 : Int) * 6854709576798278077684 * (1802359559927694519421 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082F02AtanReduced - ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F02AtanReduced * ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-294762742549569519421) (7209438239710778077684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082F02AtanRatio = N3.frac (-294762742549569519421) (7209438239710778077684) := rfl
  have hInt35 : (7209438239710778077684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (7209438239710778077684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-294762742549569519421 : Int) * 7209438239710778077684 = (-294762742549569519421 : Int) * 7209438239710778077684 := rfl
  have hBridge38 : ((q11EdgeS004G029082F02AtanReduced - ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F02AtanReduced * ((q11EdgeS004G029082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082F02AtanDown_exact : rdn q11EdgeS004G029082F02AtanRatio = q11EdgeS004G029082F02AtanDown := by
  have hBridge1 : q11EdgeS004G029082F02AtanRatio = N3.frac (-294762742549569519421) (7209438239710778077684) := rfl
  have hInt2 : 0 < (7209438239710778077684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-44954274119 : Int) * 7209438239710778077684 ≤ (-294762742549569519421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3563950316324657622700 rfl
  have hInt4 : (-294762742549569519421 : Int) * 1099511627776 < ((-44954274119 : Int)+1) * 7209438239710778077684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3645487923386120454983 rfl
  have hBridge5 : (rdn q11EdgeS004G029082F02AtanRatio) = N3.frac (-44954274119) 1099511627776 := root129_rdn_cert (-44954274119 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44954274119 : Int) * 1099511627776 = (-44954274119 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082F02AtanRatio) = q11EdgeS004G029082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082F02AtanUp_exact : rup q11EdgeS004G029082F02AtanRatio = q11EdgeS004G029082F02AtanUp := by
  have hBridge1 : q11EdgeS004G029082F02AtanRatio = N3.frac (-294762742549569519421) (7209438239710778077684) := rfl
  have hInt2 : 0 < (7209438239710778077684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-44954274118 : Int)-1) * 7209438239710778077684 < (-294762742549569519421 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3563950316324657622699 rfl
  have hInt4 : (-294762742549569519421 : Int) * 1099511627776 ≤ (-44954274118 : Int) * 7209438239710778077684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3645487923386120454984 rfl
  have hBridge5 : (rup q11EdgeS004G029082F02AtanRatio) = N3.frac (-44954274118) 1099511627776 := root129_rup_cert (-44954274118 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F02AtanUp = N3.frac (-22477137059) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-44954274118 : Int) * 549755813888 = (-22477137059 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082F02AtanRatio) = q11EdgeS004G029082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082F02AtanH0 : Rat := ((8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS004G029082F02AtanH1 : Rat := ((2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS004G029082F02AtanH2 : Rat := ((1222964917117402618842612958527683329595228929407231999122616848661224495893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G029082F02AtanH3 : Rat := ((144500800518495225717413655734182941280789650807775 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G029082F02AtanH4 : Rat := ((13279996034906825182732487 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G029082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F02AtanP1 : Rat := ((2020886761566193226161 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082F02AtanP2 : Rat := ((4083983303073495911153862278392601294797921 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082F02AtanP3 : Rat := ((8253267791638602178793312189249751824467165567678501717545611281 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082F02AtanP4 : Rat := ((16678919619783101956987691666790179151043453542580193872882913126125080070856225922241 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082F02AtanP5 : Rat := ((33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082F02AtanP6 : Rat := ((68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082F02AtanH6_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 6 0 = q11EdgeS004G029082F02AtanH6 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082F02AtanH5_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 5 1 = q11EdgeS004G029082F02AtanH5 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-2020886761566193226161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH6)) = q11EdgeS004G029082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F02AtanDown ^ 2) 5 0 q11EdgeS004G029082F02AtanH6 q11EdgeS004G029082F02AtanH5 q11EdgeS004G029082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_711e81861463f0d4 : q11EdgeS004G029082F02AtanH4 = N3.frac (13279996034906825182732487) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanH4_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 4 2 = q11EdgeS004G029082F02AtanH4 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH4 = N3.frac (13279996034906825182732487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_711e81861463f0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-2020886761566193226161 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-2020886761566193226161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH5) = N3.frac (-2020886761566193226161) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-2020886761566193226161 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13279996034906825182732487 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH5)) = N3.frac (13279996034906825182732487) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13279996034906825182732487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13279996034906825182732487 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH5)) = q11EdgeS004G029082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F02AtanDown ^ 2) 4 1 q11EdgeS004G029082F02AtanH5 q11EdgeS004G029082F02AtanH4 q11EdgeS004G029082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e26d33cdb0ecc5ff : q11EdgeS004G029082F02AtanH3 = N3.frac (144500800518495225717413655734182941280789650807775) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanH3_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 3 3 = q11EdgeS004G029082F02AtanH3 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH3 = N3.frac (144500800518495225717413655734182941280789650807775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e26d33cdb0ecc5ff
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F02AtanH4 = N3.frac (13279996034906825182732487) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_711e81861463f0d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-2020886761566193226161 : Int) * (13279996034906825182732487 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26837368180594740678734672104153952163952992407 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH4) = N3.frac (-26837368180594740678734672104153952163952992407) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26837368180594740678734672104153952163952992407 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144500800518495225717413655734182941280789650807775 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH4)) = N3.frac (144500800518495225717413655734182941280789650807775) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144500800518495225717413655734182941280789650807775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144500800518495225717413655734182941280789650807775 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH4)) = q11EdgeS004G029082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F02AtanDown ^ 2) 3 2 q11EdgeS004G029082F02AtanH4 q11EdgeS004G029082F02AtanH3 q11EdgeS004G029082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a469879cc46038f9 : q11EdgeS004G029082F02AtanH2 = N3.frac (1222964917117402618842612958527683329595228929407231999122616848661224495893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanH2_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 2 4 = q11EdgeS004G029082F02AtanH2 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH2 = N3.frac (1222964917117402618842612958527683329595228929407231999122616848661224495893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a469879cc46038f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F02AtanH3 = N3.frac (144500800518495225717413655734182941280789650807775) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e26d33cdb0ecc5ff
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-2020886761566193226161 : Int) * (144500800518495225717413655734182941280789650807775 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-292019754803544311722441897431840374643482225514387771131249766912201775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH3) = N3.frac (-292019754803544311722441897431840374643482225514387771131249766912201775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-292019754803544311722441897431840374643482225514387771131249766912201775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222964917117402618842612958527683329595228929407231999122616848661224495893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH3)) = N3.frac (1222964917117402618842612958527683329595228929407231999122616848661224495893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222964917117402618842612958527683329595228929407231999122616848661224495893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222964917117402618842612958527683329595228929407231999122616848661224495893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH3)) = q11EdgeS004G029082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F02AtanDown ^ 2) 2 3 q11EdgeS004G029082F02AtanH3 q11EdgeS004G029082F02AtanH2 q11EdgeS004G029082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2a02a8e86f672988 : q11EdgeS004G029082F02AtanH1 = N3.frac (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanH1_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 1 5 = q11EdgeS004G029082F02AtanH1 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH1 = N3.frac (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a02a8e86f672988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F02AtanH2 = N3.frac (1222964917117402618842612958527683329595228929407231999122616848661224495893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a469879cc46038f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2020886761566193226161 : Int) * (1222964917117402618842612958527683329595228929407231999122616848661224495893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2471473610862455687030187831694886531671251553216179682496898816083237112763256363647338564656773 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH2) = N3.frac (-2471473610862455687030187831694886531671251553216179682496898816083237112763256363647338564656773) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2471473610862455687030187831694886531671251553216179682496898816083237112763256363647338564656773 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH2)) = N3.frac (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH2)) = q11EdgeS004G029082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F02AtanDown ^ 2) 1 4 q11EdgeS004G029082F02AtanH2 q11EdgeS004G029082F02AtanH1 q11EdgeS004G029082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2f98f181e18a1765 : q11EdgeS004G029082F02AtanH0 = N3.frac (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanH0_exact : hsum (-q11EdgeS004G029082F02AtanDown ^ 2) 0 6 = q11EdgeS004G029082F02AtanH0 := by
  have hBridge1 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge8 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (-2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F02AtanH0 = N3.frac (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f98f181e18a1765
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F02AtanH1 = N3.frac (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_2a02a8e86f672988
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-2020886761566193226161 : Int) * (2464593552877788689479219882794137805834452471768717769606336158218580546163876578912873871847088507 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4980664483652112788403571769602520524629142737184954448216644011671230550323572168809557252891499539828742140853234831627 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH1) = N3.frac (-4980664483652112788403571769602520524629142737184954448216644011671230550323572168809557252891499539828742140853234831627) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4980664483652112788403571769602520524629142737184954448216644011671230550323572168809557252891499539828742140853234831627 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH1)) = N3.frac (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F02AtanDown ^ 2)) * q11EdgeS004G029082F02AtanH1)) = q11EdgeS004G029082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F02AtanDown ^ 2) 0 5 q11EdgeS004G029082F02AtanH1 q11EdgeS004G029082F02AtanH0 q11EdgeS004G029082F02AtanH1_exact hBridge33
theorem q11EdgeS004G029082F02AtanP0_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F02AtanP0 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b3bfffdac85ceecc : q11EdgeS004G029082F02AtanP1 = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanP1_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F02AtanP1 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP1 = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3bfffdac85ceecc
  have hBridge2 : q11EdgeS004G029082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge10 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2020886761566193226161 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02AtanP0 * (q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2020886761566193226161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (2020886761566193226161 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F02AtanP0 * (q11EdgeS004G029082F02AtanDown ^ 2)) = q11EdgeS004G029082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02AtanDown ^ 2) 0 q11EdgeS004G029082F02AtanP0 q11EdgeS004G029082F02AtanP1 q11EdgeS004G029082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4301e832595b14fb : q11EdgeS004G029082F02AtanP2 = N3.frac (4083983303073495911153862278392601294797921) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanP2_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F02AtanP2 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP2 = N3.frac (4083983303073495911153862278392601294797921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4301e832595b14fb
  have hBridge2 : q11EdgeS004G029082F02AtanP1 = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b3bfffdac85ceecc
  have hBridge3 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge10 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2020886761566193226161 : Int) * (2020886761566193226161 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (4083983303073495911153862278392601294797921 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02AtanP1 * (q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (4083983303073495911153862278392601294797921) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4083983303073495911153862278392601294797921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (4083983303073495911153862278392601294797921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F02AtanP1 * (q11EdgeS004G029082F02AtanDown ^ 2)) = q11EdgeS004G029082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02AtanDown ^ 2) 1 q11EdgeS004G029082F02AtanP1 q11EdgeS004G029082F02AtanP2 q11EdgeS004G029082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_83bf3b9b799c996f : q11EdgeS004G029082F02AtanP3 = N3.frac (8253267791638602178793312189249751824467165567678501717545611281) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanP3_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F02AtanP3 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP3 = N3.frac (8253267791638602178793312189249751824467165567678501717545611281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83bf3b9b799c996f
  have hBridge2 : q11EdgeS004G029082F02AtanP2 = N3.frac (4083983303073495911153862278392601294797921) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4301e832595b14fb
  have hBridge3 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge10 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4083983303073495911153862278392601294797921 : Int) * (2020886761566193226161 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (8253267791638602178793312189249751824467165567678501717545611281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02AtanP2 * (q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (8253267791638602178793312189249751824467165567678501717545611281) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8253267791638602178793312189249751824467165567678501717545611281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (8253267791638602178793312189249751824467165567678501717545611281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F02AtanP2 * (q11EdgeS004G029082F02AtanDown ^ 2)) = q11EdgeS004G029082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02AtanDown ^ 2) 2 q11EdgeS004G029082F02AtanP2 q11EdgeS004G029082F02AtanP3 q11EdgeS004G029082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_5d4f35cf75f4e0df : q11EdgeS004G029082F02AtanP4 = N3.frac (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanP4_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F02AtanP4 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP4 = N3.frac (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d4f35cf75f4e0df
  have hBridge2 : q11EdgeS004G029082F02AtanP3 = N3.frac (8253267791638602178793312189249751824467165567678501717545611281) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_83bf3b9b799c996f
  have hBridge3 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge10 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8253267791638602178793312189249751824467165567678501717545611281 : Int) * (2020886761566193226161 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02AtanP3 * (q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F02AtanP3 * (q11EdgeS004G029082F02AtanDown ^ 2)) = q11EdgeS004G029082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02AtanDown ^ 2) 3 q11EdgeS004G029082F02AtanP3 q11EdgeS004G029082F02AtanP4 q11EdgeS004G029082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_90b24f84804394c1 : q11EdgeS004G029082F02AtanP5 = N3.frac (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanP5_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F02AtanP5 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP5 = N3.frac (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90b24f84804394c1
  have hBridge2 : q11EdgeS004G029082F02AtanP4 = N3.frac (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_5d4f35cf75f4e0df
  have hBridge3 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge10 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16678919619783101956987691666790179151043453542580193872882913126125080070856225922241 : Int) * (2020886761566193226161 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02AtanP4 * (q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F02AtanP4 * (q11EdgeS004G029082F02AtanDown ^ 2)) = q11EdgeS004G029082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02AtanDown ^ 2) 4 q11EdgeS004G029082F02AtanP4 q11EdgeS004G029082F02AtanP5 q11EdgeS004G029082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_49568ebd15ce0665 : q11EdgeS004G029082F02AtanP6 = N3.frac (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanP6_exact : (q11EdgeS004G029082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F02AtanP6 := by
  have hBridge1 : q11EdgeS004G029082F02AtanP6 = N3.frac (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49568ebd15ce0665
  have hBridge2 : q11EdgeS004G029082F02AtanP5 = N3.frac (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_90b24f84804394c1
  have hBridge3 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-44954274119 : Int) * (-44954274119 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (2020886761566193226161 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F02AtanDown ^ 2) = (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanDown) := pow_two q11EdgeS004G029082F02AtanDown
  have hBridge10 : (q11EdgeS004G029082F02AtanDown ^ 2) = N3.frac (2020886761566193226161) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33706207856846315744794611505465150213350201556919316649295000392647719261950941878814385379907309312946801 : Int) * (2020886761566193226161 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F02AtanP5 * (q11EdgeS004G029082F02AtanDown ^ 2)) = N3.frac (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F02AtanP5 * (q11EdgeS004G029082F02AtanDown ^ 2)) = q11EdgeS004G029082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F02AtanDown ^ 2) 5 q11EdgeS004G029082F02AtanP5 q11EdgeS004G029082F02AtanP6 q11EdgeS004G029082F02AtanP5_exact hBridge19
def q11EdgeS004G029082F02AtanSeries : QI := ⟨((-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871 : Rat) / (45045 * 2 ^ 520)), ((-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS004G029082F02AtanShifted : QI := ⟨((3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G029082F02AtanPositive : QI := ⟨((20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS004G029082F02AtanValue : QI := ⟨((1502681187629 : Rat) / 1099511627776), ((1502681187631 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_4e6b77ce0e34acc7 : q11EdgeS004G029082F02AtanSeries.lo = N3.frac (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaf8974b11880fe9 : q11EdgeS004G029082F02AtanSeries.hi = N3.frac (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanSeries_exact : atser q11EdgeS004G029082F02AtanRatio = q11EdgeS004G029082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082F02AtanRatio q11EdgeS004G029082F02AtanDown q11EdgeS004G029082F02AtanUp q11EdgeS004G029082F02AtanH0 q11EdgeS004G029082F02AtanP6 q11EdgeS004G029082F02AtanSeries
    q11EdgeS004G029082F02AtanDown_exact q11EdgeS004G029082F02AtanUp_exact q11EdgeS004G029082F02AtanH0_exact q11EdgeS004G029082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F02AtanDown = N3.frac (-44954274119) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082F02AtanUp = N3.frac (-22477137059) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082F02AtanH0 = N3.frac (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2f98f181e18a1765
  have hBridge7 : q11EdgeS004G029082F02AtanP6 = N3.frac (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_49568ebd15ce0665
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-44954274119 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44954274118 rfl
  have hBridge11 : q11EdgeS004G029082F02AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-44954274119 : Int) * (8942515163087486150369356359220833624027801429416074517510018026401672779738031167222911591862786086385575748744716829716213 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-402004277954748842782320098870009187990237970334870243965076015687492177340484162100704295677902335562436386136708670516095284180591347 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanH0) = N3.frac (-402004277954748842782320098870009187990237970334870243965076015687492177340484162100704295677902335562436386136708670516095284180591347) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082F02AtanDown) = N3.frac (44954274119) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-44954274119) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (44954274119 : Int) * (68116429240499129268402346218244911843643710265311063033338899243035434471842323388059083427885156353612267125243830623954460961 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) = N3.frac (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) / (13 : Rat)) = N3.frac (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-402004277954748842782320098870009187990237970334870243965076015687492177340484162100704295677902335562436386136708670516095284180591347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanH0) - (((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) / (13 : Rat))) = N3.frac (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-402004277954748842782320098870009187990237970334870243965076015687492177340484162100704295677902335562436386136708670516095284180591347 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3062124632084864833512574997077724766096149019037007744404004512397136522877461792532652847785039487171460352189263266582855645813678168359 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6317913565795415304128512511906009948196388728365650764162742109646322751786265546434376113698748511201205831551851253075383175602459920592772684171323636404001 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanH0) + (((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) / (13 : Rat))) = N3.frac (-6317913565795415304128512511906009948196388728365650764162742109646322751786265546434376113698748511201205831551851253075383175602459920592772684171323636404001) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-22477137059 : Int) * 1099511627776 - (-44954274119 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G029082F02AtanUp - q11EdgeS004G029082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-6317913565795415304128512511906009948196388728365650764162742109646322751786265546434376113698748511201205831551851253075383175602459920592772684171323636404001 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanH0) + (((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F02AtanUp - q11EdgeS004G029082F02AtanDown)) = N3.frac (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082F02AtanSeries.lo = N3.frac (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6b77ce0e34acc7
  have hBridge53 : q11EdgeS004G029082F02AtanSeries.hi = N3.frac (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaf8974b11880fe9
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanH0) - (((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) / (13 : Rat))) = q11EdgeS004G029082F02AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082F02AtanDown * q11EdgeS004G029082F02AtanH0) + (((-q11EdgeS004G029082F02AtanDown) * q11EdgeS004G029082F02AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F02AtanUp - q11EdgeS004G029082F02AtanDown)) = q11EdgeS004G029082F02AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_41484e1d62b1814f : q11EdgeS004G029082F02AtanShifted.lo = N3.frac (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b79ef9063729f8a3 : q11EdgeS004G029082F02AtanShifted.hi = N3.frac (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanShifted_exact : atanS q11EdgeS004G029082F02AtanReduced = q11EdgeS004G029082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082F02AtanReduced q11EdgeS004G029082F02AtanRatio q11EdgeS004G029082F02AtanIndex q11EdgeS004G029082F02AtanSeries q11EdgeS004G029082F02AtanShifted
    q11EdgeS004G029082F02AtanIndex_exact q11EdgeS004G029082F02AtanRatio_exact q11EdgeS004G029082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082F02AtanSeries.lo = N3.frac (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4e6b77ce0e34acc7
  have hBridge9 : q11EdgeS004G029082F02AtanSeries.hi = N3.frac (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaf8974b11880fe9
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6317913565795415325349036212254123244438533458114283393209054811572786420506016817346532217239558733452490066702174899173603416274054358011962309660113343131871 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G029082F02AtanSeries.lo) = N3.frac (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-6317913565654796140679528641843425900980355552123205160826398484155872026539940676459239771340429322788710835710956848963019414274134466528299143359701795426081 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G029082F02AtanSeries.hi) = N3.frac (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082F02AtanShifted.lo = N3.frac (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41484e1d62b1814f
  have hBridge21 : q11EdgeS004G029082F02AtanShifted.hi = N3.frac (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b79ef9063729f8a3
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G029082F02AtanSeries.lo) = q11EdgeS004G029082F02AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G029082F02AtanSeries.hi) = q11EdgeS004G029082F02AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082F02AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_ea74616bc0f70c33 : q11EdgeS004G029082F02AtanPositive.lo = N3.frac (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_970fbca35f02ced8 : q11EdgeS004G029082F02AtanPositive.hi = N3.frac (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F02AtanPositive_exact : atanP q11EdgeS004G029082F02AtanMagnitude = q11EdgeS004G029082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082F02AtanMagnitude q11EdgeS004G029082F02AtanReduced q11EdgeS004G029082F02AtanShifted q11EdgeS004G029082F02AtanPositive
    q11EdgeS004G029082F02AtanReduced_exact q11EdgeS004G029082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F02AtanMagnitude = N3.frac (1713677394199569519421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (1 : Int) * 354728662912500000000 < (1713677394199569519421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1358948731287069519420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082F02AtanShifted.lo = N3.frac (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_41484e1d62b1814f
  have hBridge24 : q11EdgeS004G029082F02AtanShifted.hi = N3.frac (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b79ef9063729f8a3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3009684256328538856444290307011858780012997448121729397925262316856162043886000083787728748382150897193610957362262457695502884669783472162448340385937064004338849907733316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F02AtanShifted.hi) = N3.frac (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3009684256315128365933470644821299330047564553654785696195053153141574871746617745511218010143313003942989168383226768280569077835891684944931887000597443039685129328168909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F02AtanShifted.lo) = N3.frac (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082F02AtanPositive.lo = N3.frac (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea74616bc0f70c33
  have hBridge46 : q11EdgeS004G029082F02AtanPositive.hi = N3.frac (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_970fbca35f02ced8
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F02AtanShifted.hi) = q11EdgeS004G029082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F02AtanShifted.lo) = q11EdgeS004G029082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082F02AtanValue_exact : atanI q11EdgeS004G029082F02AtanArgument = q11EdgeS004G029082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082F02AtanArgument q11EdgeS004G029082F02AtanMagnitude q11EdgeS004G029082F02AtanPositive q11EdgeS004G029082F02AtanValue
    q11EdgeS004G029082F02AtanMagnitude_exact q11EdgeS004G029082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F02AtanArgument = N3.frac (1713677394199569519421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (1713677394199569519421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1713677394199569519421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F02AtanPositive.lo = N3.frac (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ea74616bc0f70c33
  have hBridge10 : q11EdgeS004G029082F02AtanPositive.hi = N3.frac (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_970fbca35f02ced8
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1502681187629 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7009842776051219164568516963604044501394294740300637822639213701374182800069449699353187818242275075140347707073532674464938167544795317249889250435115843272957197164899991552 rfl
  have hInt13 : (20151688722131958073528678320853539676916435365810197159962520009816455110298701568820877199317736454293065868635590636714726330789948623244655431592677880139146069824412695377 : Int) * 1099511627776 < ((1502681187629 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7735145217216951888905896025755875879765569356100347521588272266214851885835406833118502312639760200745821361579061665396080964566145435758829102091228348727042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS004G029082F02AtanPositive.lo) = N3.frac (1502681187629) 1099511627776 := root129_rdn_cert (1502681187629 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1502681187631 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 7009845114670405376301879131316755679564945090147160344753077943815553135116074881948465605350402005946792109960456337623410332333166543806259611138594752413317128443444330495 rfl
  have hInt17 : (20151688722145368564113222923010439982149240325223940463598528494013047209159221336935333110986098630206046108269036502509090982967103382161476980638572204868843382166608823471 : Int) * 1099511627776 ≤ (1502681187631 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 7735142878597765677172533858043164701594919006253824999474408023773481550788781650523224525531633269939376958692138002237608799777774209202458741387749439586682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS004G029082F02AtanPositive.hi) = N3.frac (1502681187631) 1099511627776 := root129_rup_cert (1502681187631 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082F02AtanValue.lo = N3.frac (1502681187629) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082F02AtanValue.hi = N3.frac (1502681187631) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1502681187629 : Int) * 1099511627776 = (1502681187629 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082F02AtanPositive.lo) = q11EdgeS004G029082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1502681187631 : Int) * 1099511627776 = (1502681187631 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082F02AtanPositive.hi) = q11EdgeS004G029082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082F02 : EV := ⟨⟨((475527876791 : Rat) / 137438953472), ((3804223014341 : Rat) / 1099511627776)⟩, ⟨((3305275383169 : Rat) / 2199023255552), ((1652637691587 : Rat) / 1099511627776)⟩, ⟨((1502681187629 : Rat) / 1099511627776), ((1502681187631 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082F02AtU_exact : edge q11EdgeS004G029082F02U q11EdgeS004G029082Y = q11EdgeS004G029082F02 := by
  refine q11Edge082_exact q11EdgeS004G029082F02U q11EdgeS004G029082Y q11EdgeS004G029082F02LogArgument q11EdgeS004G029082F02AtanArgument q11EdgeS004G029082F02LogValue q11EdgeS004G029082F02AtanValue q11EdgeS004G029082F02
    q11EdgeS004G029082F02LogArgument_exact q11EdgeS004G029082F02AtanArgument_exact q11EdgeS004G029082F02LogValue_exact q11EdgeS004G029082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F02U = N3.frac (1713677394199569519421) (389284149374231645000) := rfl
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
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (1713677394199569519421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1713677394199569519421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082F02LogValue.lo = N3.frac (3305275383169) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082F02LogValue.hi = N3.frac (1652637691587) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3305275383169 : Int) * (2199023255552 : Int) = (3305275383169 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) = N3.frac (3305275383169) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1652637691587 : Int) * (1099511627776 : Int) = (1652637691587 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) = N3.frac (1652637691587) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082F02AtanValue.lo = N3.frac (1502681187629) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082F02AtanValue.hi = N3.frac (1502681187631) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3305275383169 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1106252127617 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) - (1 : Rat)) = N3.frac (1106252127617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1713677394199569519421 : Int) * (1106252127617 : Int) * (856044897491713935566480343040000 : Int) = (1895759263382430195564983451949757 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) - (1 : Rat))) = N3.frac (1895759263382430195564983451949757) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (1502681187629 : Int) * (2675140304661606048645251072 : Int) = (3331525552946266913184140625 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.lo) = N3.frac (3331525552946266913184140625) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1895759263382430195564983451949757 : Int) * 2675140304661606048645251072 + (3331525552946266913184140625 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (2961847440325235607783908451949757 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.lo)) = N3.frac (2961847440325235607783908451949757) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1652637691587 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (553126063811 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) - (1 : Rat)) = N3.frac (553126063811) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1713677394199569519421 : Int) * (553126063811 : Int) * (428022448745856967783240171520000 : Int) = (947879631695499291267990649773431 : Int) * 389284149374231645000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) - (1 : Rat))) = N3.frac (947879631695499291267990649773431) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (1502681187631 : Int) * (2675140304661606048645251072 : Int) = (3331525552950701021470546875 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.hi) = N3.frac (3331525552950701021470546875) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (428022448745856967783240171520000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((947879631695499291267990649773431 : Int) * 2675140304661606048645251072 + (3331525552950701021470546875 : Int) * 428022448745856967783240171520000) * (428022448745856967783240171520000 : Int) = (1480923720167611454703278149773431 : Int) * 428022448745856967783240171520000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.hi)) = N3.frac (1480923720167611454703278149773431) (428022448745856967783240171520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3804223014328 : Int) * 856044897491713935566480343040000 ≤ (2961847440325235607783908451949757 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147071601402059225453324960530432 rfl
  have hInt80 : (2961847440325235607783908451949757 : Int) * 1099511627776 < ((3804223014328 : Int)+1) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 708973296089654710113155382509567 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.lo))) = N3.frac (3804223014328) 1099511627776 := root129_rdn_cert (3804223014328 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (428022448745856967783240171520000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3804223014341 : Int)-1) * 428022448745856967783240171520000 < (1480923720167611454703278149773431 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 427843547854456508685624809619455 rfl
  have hInt84 : (1480923720167611454703278149773431 : Int) * 1099511627776 ≤ (3804223014341 : Int) * 428022448745856967783240171520000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178900891400459097615361900544 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.hi))) = N3.frac (3804223014341) 1099511627776 := root129_rup_cert (3804223014341 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082F02.g.lo = N3.frac (475527876791) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3804223014328 : Int) * 137438953472 = (475527876791 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.lo))) = q11EdgeS004G029082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082F02.g.hi = N3.frac (3804223014341) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3804223014341 : Int) * 1099511627776 = (3804223014341 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F02AtanValue.hi))) = q11EdgeS004G029082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082F02.l.lo = N3.frac (3305275383169) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3305275383169 : Int) * 2199023255552 = (3305275383169 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.lo) = q11EdgeS004G029082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082F02.l.hi = N3.frac (1652637691587) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1652637691587 : Int) * 1099511627776 = (1652637691587 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F02LogValue.hi) = q11EdgeS004G029082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082F02.a.lo = N3.frac (1502681187629) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1502681187629 : Int) * 1099511627776 = (1502681187629 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082F02AtanValue.lo = q11EdgeS004G029082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082F02.a.hi = N3.frac (1502681187631) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1502681187631 : Int) * 1099511627776 = (1502681187631 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082F02AtanValue.hi = q11EdgeS004G029082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082F02_exact : edge (q11EdgeS004G029082X + frequencyEdge 2) q11EdgeS004G029082Y = q11EdgeS004G029082F02 := by
  rw [q11EdgeS004G029082F02U_exact]
  exact q11EdgeS004G029082F02AtU_exact

end Li2Lean.P0.Q11Data
end
