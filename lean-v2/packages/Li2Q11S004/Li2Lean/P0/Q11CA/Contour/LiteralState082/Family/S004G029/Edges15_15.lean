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
def q11EdgeS004G029082E2U : Rat := ((-38101277984472883079 : Rat) / 389284149374231645000)
def q11EdgeS004G029082E2LogArgument : Rat := ((127284131675740130986206291283878404520241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082E2AtanArgument : Rat := ((-38101277984472883079 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082E2U_exact : q11EdgeS004G029082X - 2 = q11EdgeS004G029082E2U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 1 - (2 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (-38101277984472883079 : Int) * 389284149374231645000 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082X - (2 : Rat)) = N3.frac (-38101277984472883079) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082E2U = N3.frac (-38101277984472883079) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (-38101277984472883079 : Int) * 389284149374231645000 = (-38101277984472883079 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X - (2 : Rat)) = q11EdgeS004G029082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082E2LogArgument_exact : q11EdgeS004G029082E2U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082E2LogArgument := by
  have hBridge1 : q11EdgeS004G029082E2U = N3.frac (-38101277984472883079) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-38101277984472883079 : Int) * (-38101277984472883079 : Int) * (151542148954019096045439534119406025000000 : Int) = (1451707384050078003550041283878404520241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082E2U * q11EdgeS004G029082E2U) = N3.frac (1451707384050078003550041283878404520241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2U ^ 2) = (q11EdgeS004G029082E2U * q11EdgeS004G029082E2U) := pow_two q11EdgeS004G029082E2U
  have hBridge8 : (q11EdgeS004G029082E2U ^ 2) = N3.frac (1451707384050078003550041283878404520241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1451707384050078003550041283878404520241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (127284131675740130986206291283878404520241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082E2U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082E2LogArgument = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127284131675740130986206291283878404520241 : Int) * 151542148954019096045439534119406025000000 = (127284131675740130986206291283878404520241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082E2U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082E2AtanArgument_exact : q11EdgeS004G029082E2U / q11EdgeS004G029082Y = q11EdgeS004G029082E2AtanArgument := by
  have hBridge1 : q11EdgeS004G029082E2U = N3.frac (-38101277984472883079) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-38101277984472883079 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (-38101277984472883079 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082E2U / q11EdgeS004G029082Y) = N3.frac (-38101277984472883079) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082E2AtanArgument = N3.frac (-38101277984472883079) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (-38101277984472883079 : Int) * 354728662912500000000 = (-38101277984472883079 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082E2U / q11EdgeS004G029082Y) = q11EdgeS004G029082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082E2LogK : Int := 0
def q11EdgeS004G029082E2LogDown : Rat := ((230876993257 : Rat) / 274877906944)
def q11EdgeS004G029082E2LogUp : Rat := ((923507973029 : Rat) / 1099511627776)
def q11EdgeS004G029082E2LogY : Rat := ((-44000913687 : Rat) / 505754900201)
theorem q11EdgeS004G029082E2LogK_exact : logRed q11EdgeS004G029082E2LogArgument = q11EdgeS004G029082E2LogK := by
  have hBridge1 : q11EdgeS004G029082E2LogArgument = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20564568124284103410606933695178043326639 : Int) * 127284131675740130986206291283878404520241 + (17272707395619160432421565136002124294978 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082E2LogArgument.num = (127284131675740130986206291283878404520241 : Int) ∧ q11EdgeS004G029082E2LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (-20564568124284103410606933695178043326639) (17272707395619160432421565136002124294978) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 127284131675740130986206291283878404520241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (127284131675740130986206291283878404520241 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 127284131675740130986206291283878404520241 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127284131675740130986206291283878404520241 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (127284131675740130986206291283878404520241 : Int) * 151542148954019096045439534119406025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082E2LogArgument / pow2z (0 : Int)) = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (127284131675740130986206291283878404520241 : Int) * 3 ≤ (4 : Int) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224316200788855991223139262625988886439277 rfl
  have hBridge42 : (q11EdgeS004G029082E2LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt45 : (2 : Int) * 151542148954019096045439534119406025000000 ≤ (127284131675740130986206291283878404520241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78768097119182200867739805612823163560723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082E2LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS004G029082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082E2LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 127284131675740130986206291283878404520241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082E2LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS004G029082E2LogDown_exact : rdn (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK) = q11EdgeS004G029082E2LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G029082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G029082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogArgument = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127284131675740130986206291283878404520241 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (127284131675740130986206291283878404520241 : Int) * 151542148954019096045439534119406025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK) = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151542148954019096045439534119406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (923507973028 : Int) * 151542148954019096045439534119406025000000 ≤ (127284131675740130986206291283878404520241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14328267282420794519840393423284549814016 rfl
  have hInt18 : (127284131675740130986206291283878404520241 : Int) * 1099511627776 < ((923507973028 : Int)+1) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137213881671598301525599140696121475185983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK)) = N3.frac (923507973028) 1099511627776 := root129_rdn_cert (923507973028 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082E2LogDown = N3.frac (230876993257) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923507973028 : Int) * 274877906944 = (230876993257 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK)) = q11EdgeS004G029082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082E2LogUp_exact : rup (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK) = q11EdgeS004G029082E2LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt3 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082E2LogK = pow2z (0 : Int) := by simp only [q11EdgeS004G029082E2LogK]
  have hBridge8 : pow2z q11EdgeS004G029082E2LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogArgument = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (127284131675740130986206291283878404520241 : Int) * 1 * (151542148954019096045439534119406025000000 : Int) = (127284131675740130986206291283878404520241 : Int) * 151542148954019096045439534119406025000000 * (1 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK) = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (151542148954019096045439534119406025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((923507973029 : Int)-1) * 151542148954019096045439534119406025000000 < (127284131675740130986206291283878404520241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14328267282420794519840393423284549814015 rfl
  have hInt18 : (127284131675740130986206291283878404520241 : Int) * 1099511627776 ≤ (923507973029 : Int) * 151542148954019096045439534119406025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 137213881671598301525599140696121475185984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK)) = N3.frac (923507973029) 1099511627776 := root129_rup_cert (923507973029 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082E2LogUp = N3.frac (923507973029) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (923507973029 : Int) * 1099511627776 = (923507973029 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082E2LogArgument / pow2z q11EdgeS004G029082E2LogK)) = q11EdgeS004G029082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082E2LogY_exact : logCoordinate q11EdgeS004G029082E2LogDown = q11EdgeS004G029082E2LogY := by
  have hBridge1 : q11EdgeS004G029082E2LogDown = N3.frac (230876993257) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((230876993257 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-44000913687 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082E2LogDown - (1 : Rat)) = N3.frac (-44000913687) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((230876993257 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (505754900201 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082E2LogDown + (1 : Rat)) = N3.frac (505754900201) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-44000913687 : Int) * 274877906944 * (505754900201 : Int) = (-44000913687 : Int) * 274877906944 * (505754900201 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082E2LogDown - (1 : Rat)) / (q11EdgeS004G029082E2LogDown + (1 : Rat))) = N3.frac (-44000913687) (505754900201) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082E2LogDown = ((q11EdgeS004G029082E2LogDown - (1 : Rat)) / (q11EdgeS004G029082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082E2LogDown = N3.frac (-44000913687) (505754900201) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt23 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-44000913687 : Int) * 505754900201 = (-44000913687 : Int) * 505754900201 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082E2LogDown = q11EdgeS004G029082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082E2LogH0 : Rat := ((422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412 : Rat) / 421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385)
def q11EdgeS004G029082E2LogH1 : Rat := ((1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449 : Rat) / 4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155)
def q11EdgeS004G029082E2LogH2 : Rat := ((1295647428328912011002023471414645538594020013451027958131238216191366752 : Rat) / 6443195742063445470361762793473373508193804481216597164733505964650462385)
def q11EdgeS004G029082E2LogH3 : Rat := ((723965791613926698647641708788359684440681686295 : Rat) / 5037918324169592042053469127253600034727711741677)
def q11EdgeS004G029082E2LogH4 : Rat := ((2831092933498175583650132 : Rat) / 25323013888655023514199699)
def q11EdgeS004G029082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082E2LogP1 : Rat := ((1936080405290823933969 : Rat) / 255788019077323469840401)
def q11EdgeS004G029082E2LogP2 : Rat := ((3748407335751081064809368115459205272092961 : Rat) / 65427510703501195351343754899397403048411840801)
def q11EdgeS004G029082E2LogP3 : Rat := ((7257217993796050574645340281384830786554797012693584968293692209 : Rat) / 16735573356008949273666916346684087034269622029134018609697418090001201)
def q11EdgeS004G029082E2LogP4 : Rat := ((14050557554712517770586214407319998097676477863575836745735761380595000346589425747521 : Rat) / 4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601)
def q11EdgeS004G029082E2LogP5 : Rat := ((27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849 : Rat) / 1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001)
def q11EdgeS004G029082E2LogP6 : Rat := ((52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681 : Rat) / 280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401)
theorem q11EdgeS004G029082E2LogH6_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 6 0 = q11EdgeS004G029082E2LogH6 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082E2LogH5_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 5 1 = q11EdgeS004G029082E2LogH5 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E2LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1936080405290823933969 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 255788019077323469840401 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH6)) = q11EdgeS004G029082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 5 0 q11EdgeS004G029082E2LogH6 q11EdgeS004G029082E2LogH5 q11EdgeS004G029082E2LogH6_exact hBridge32
theorem q11EdgeS004G029082E2LogH4_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 4 2 = q11EdgeS004G029082E2LogH4 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH4 = N3.frac (2831092933498175583650132) (25323013888655023514199699) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E2LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2813668209850558168244411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1936080405290823933969 : Int) * (1 : Int) * (2813668209850558168244411 : Int) = (1936080405290823933969 : Int) * 255788019077323469840401 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH5) = N3.frac (1936080405290823933969) (2813668209850558168244411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2813668209850558168244411 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (25323013888655023514199699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2813668209850558168244411 + (1936080405290823933969 : Int) * 9) * (25323013888655023514199699 : Int) = (2831092933498175583650132 : Int) * 9 * 2813668209850558168244411 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH5)) = N3.frac (2831092933498175583650132) (25323013888655023514199699) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (25323013888655023514199699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25323013888655023514199699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2831092933498175583650132 : Int) * 25323013888655023514199699 = (2831092933498175583650132 : Int) * 25323013888655023514199699 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH5)) = q11EdgeS004G029082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 4 1 q11EdgeS004G029082E2LogH5 q11EdgeS004G029082E2LogH4 q11EdgeS004G029082E2LogH5_exact hBridge32
theorem q11EdgeS004G029082E2LogH3_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 3 3 = q11EdgeS004G029082E2LogH3 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH3 = N3.frac (723965791613926698647641708788359684440681686295) (5037918324169592042053469127253600034727711741677) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E2LogH4 = N3.frac (2831092933498175583650132) (25323013888655023514199699) := rfl
  have hInt19 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (25323013888655023514199699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (719702617738513148864781303893371433532530248811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1936080405290823933969 : Int) * (2831092933498175583650132 : Int) * (719702617738513148864781303893371433532530248811 : Int) = (609024839344792826122914984998321558307348212 : Int) * 255788019077323469840401 * 25323013888655023514199699 := rfl
  have hBridge23 : ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH4) = N3.frac (609024839344792826122914984998321558307348212) (719702617738513148864781303893371433532530248811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (719702617738513148864781303893371433532530248811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5037918324169592042053469127253600034727711741677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 719702617738513148864781303893371433532530248811 + (609024839344792826122914984998321558307348212 : Int) * 7) * (5037918324169592042053469127253600034727711741677 : Int) = (723965791613926698647641708788359684440681686295 : Int) * 7 * 719702617738513148864781303893371433532530248811 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH4)) = N3.frac (723965791613926698647641708788359684440681686295) (5037918324169592042053469127253600034727711741677) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5037918324169592042053469127253600034727711741677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5037918324169592042053469127253600034727711741677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (723965791613926698647641708788359684440681686295 : Int) * 5037918324169592042053469127253600034727711741677 = (723965791613926698647641708788359684440681686295 : Int) * 5037918324169592042053469127253600034727711741677 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH4)) = q11EdgeS004G029082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 3 2 q11EdgeS004G029082E2LogH4 q11EdgeS004G029082E2LogH3 q11EdgeS004G029082E2LogH4_exact hBridge32
theorem q11EdgeS004G029082E2LogH2_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 2 4 = q11EdgeS004G029082E2LogH2 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH2 = N3.frac (1295647428328912011002023471414645538594020013451027958131238216191366752) (6443195742063445470361762793473373508193804481216597164733505964650462385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E2LogH3 = N3.frac (723965791613926698647641708788359684440681686295) (5037918324169592042053469127253600034727711741677) := rfl
  have hInt19 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5037918324169592042053469127253600034727711741677 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1288639148412689094072352558694674701638760896243319432946701192930092477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1936080405290823933969 : Int) * (723965791613926698647641708788359684440681686295 : Int) * (1288639148412689094072352558694674701638760896243319432946701192930092477 : Int) = (1401655983244583385934182543994167391051823441541705036907404652254855 : Int) * 255788019077323469840401 * 5037918324169592042053469127253600034727711741677 := rfl
  have hBridge23 : ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH3) = N3.frac (1401655983244583385934182543994167391051823441541705036907404652254855) (1288639148412689094072352558694674701638760896243319432946701192930092477) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1288639148412689094072352558694674701638760896243319432946701192930092477 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6443195742063445470361762793473373508193804481216597164733505964650462385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1288639148412689094072352558694674701638760896243319432946701192930092477 + (1401655983244583385934182543994167391051823441541705036907404652254855 : Int) * 5) * (6443195742063445470361762793473373508193804481216597164733505964650462385 : Int) = (1295647428328912011002023471414645538594020013451027958131238216191366752 : Int) * 5 * 1288639148412689094072352558694674701638760896243319432946701192930092477 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH3)) = N3.frac (1295647428328912011002023471414645538594020013451027958131238216191366752) (6443195742063445470361762793473373508193804481216597164733505964650462385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6443195742063445470361762793473373508193804481216597164733505964650462385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6443195742063445470361762793473373508193804481216597164733505964650462385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1295647428328912011002023471414645538594020013451027958131238216191366752 : Int) * 6443195742063445470361762793473373508193804481216597164733505964650462385 = (1295647428328912011002023471414645538594020013451027958131238216191366752 : Int) * 6443195742063445470361762793473373508193804481216597164733505964650462385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH3)) = q11EdgeS004G029082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 2 3 q11EdgeS004G029082E2LogH3 q11EdgeS004G029082E2LogH2 q11EdgeS004G029082E2LogH3_exact hBridge32
theorem q11EdgeS004G029082E2LogH1_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 1 5 = q11EdgeS004G029082E2LogH1 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH1 = N3.frac (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449) (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E2LogH2 = N3.frac (1295647428328912011002023471414645538594020013451027958131238216191366752) (6443195742063445470361762793473373508193804481216597164733505964650462385) := rfl
  have hInt19 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6443195742063445470361762793473373508193804481216597164733505964650462385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1648092275389853940815601484977030159791961128507777555143194266594294416451333585260426803816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1936080405290823933969 : Int) * (1295647428328912011002023471414645538594020013451027958131238216191366752 : Int) * (1648092275389853940815601484977030159791961128507777555143194266594294416451333585260426803816385 : Int) = (2508477598153053721613594225057236332868634431355979374335196975465991018337541950951509998688 : Int) * 255788019077323469840401 * 6443195742063445470361762793473373508193804481216597164733505964650462385 := rfl
  have hBridge23 : ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH2) = N3.frac (2508477598153053721613594225057236332868634431355979374335196975465991018337541950951509998688) (1648092275389853940815601484977030159791961128507777555143194266594294416451333585260426803816385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1648092275389853940815601484977030159791961128507777555143194266594294416451333585260426803816385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1648092275389853940815601484977030159791961128507777555143194266594294416451333585260426803816385 + (2508477598153053721613594225057236332868634431355979374335196975465991018337541950951509998688 : Int) * 3) * (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 : Int) = (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449 : Int) * 3 * 1648092275389853940815601484977030159791961128507777555143194266594294416451333585260426803816385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH2)) = N3.frac (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449) (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449 : Int) * 4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 = (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449 : Int) * 4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH2)) = q11EdgeS004G029082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 1 4 q11EdgeS004G029082E2LogH2 q11EdgeS004G029082E2LogH1 q11EdgeS004G029082E2LogH2_exact hBridge32
theorem q11EdgeS004G029082E2LogH0_exact : hsum (q11EdgeS004G029082E2LogY ^ 2) 0 6 = q11EdgeS004G029082E2LogH0 := by
  have hBridge1 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt2 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge6 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge8 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E2LogH0 = N3.frac (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412) (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E2LogH1 = N3.frac (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449) (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155) := rfl
  have hInt19 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1936080405290823933969 : Int) * (1655617708184313101980442267652201868790567031801845493266199857520692389506346211113281333812449 : Int) * (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) = (1068469667822716660057334250695725032815632820019057056899019076595197986286339858006457228217936239521812305002060027 : Int) * 255788019077323469840401 * 4944276826169561822446804454931090479375883385523332665429582799782883249354000755781280411449155 := rfl
  have hBridge23 : ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH1) = N3.frac (1068469667822716660057334250695725032815632820019057056899019076595197986286339858006457228217936239521812305002060027) (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 + (1068469667822716660057334250695725032815632820019057056899019076595197986286339858006457228217936239521812305002060027 : Int) * 1) * (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) = (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412 : Int) * 1 * 421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH1)) = N3.frac (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412) (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412 : Int) * 421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 = (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412 : Int) * 421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082E2LogY ^ 2) * q11EdgeS004G029082E2LogH1)) = q11EdgeS004G029082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 0 5 q11EdgeS004G029082E2LogH1 q11EdgeS004G029082E2LogH0 q11EdgeS004G029082E2LogH1_exact hBridge32
theorem q11EdgeS004G029082E2LogP0_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082E2LogP0 := by
  have hBridge1 : q11EdgeS004G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082E2LogP1_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082E2LogP1 := by
  have hBridge1 : q11EdgeS004G029082E2LogP1 = N3.frac (1936080405290823933969) (255788019077323469840401) := rfl
  have hBridge2 : q11EdgeS004G029082E2LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt4 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge8 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge10 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1936080405290823933969 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 1 * 255788019077323469840401 := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogP0 * (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1936080405290823933969 : Int) * 255788019077323469840401 = (1936080405290823933969 : Int) * 255788019077323469840401 := rfl
  have hBridge19 : (q11EdgeS004G029082E2LogP0 * (q11EdgeS004G029082E2LogY ^ 2)) = q11EdgeS004G029082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 0 q11EdgeS004G029082E2LogP0 q11EdgeS004G029082E2LogP1 q11EdgeS004G029082E2LogP0_exact hBridge19
theorem q11EdgeS004G029082E2LogP2_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082E2LogP2 := by
  have hBridge1 : q11EdgeS004G029082E2LogP2 = N3.frac (3748407335751081064809368115459205272092961) (65427510703501195351343754899397403048411840801) := rfl
  have hBridge2 : q11EdgeS004G029082E2LogP1 = N3.frac (1936080405290823933969) (255788019077323469840401) := rfl
  have hBridge3 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt4 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge8 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge10 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge9.trans hBridge8
  have hInt11 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (65427510703501195351343754899397403048411840801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1936080405290823933969 : Int) * (1936080405290823933969 : Int) * (65427510703501195351343754899397403048411840801 : Int) = (3748407335751081064809368115459205272092961 : Int) * 255788019077323469840401 * 255788019077323469840401 := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogP1 * (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (3748407335751081064809368115459205272092961) (65427510703501195351343754899397403048411840801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (65427510703501195351343754899397403048411840801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (65427510703501195351343754899397403048411840801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3748407335751081064809368115459205272092961 : Int) * 65427510703501195351343754899397403048411840801 = (3748407335751081064809368115459205272092961 : Int) * 65427510703501195351343754899397403048411840801 := rfl
  have hBridge19 : (q11EdgeS004G029082E2LogP1 * (q11EdgeS004G029082E2LogY ^ 2)) = q11EdgeS004G029082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 1 q11EdgeS004G029082E2LogP1 q11EdgeS004G029082E2LogP2 q11EdgeS004G029082E2LogP1_exact hBridge19
theorem q11EdgeS004G029082E2LogP3_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082E2LogP3 := by
  have hBridge1 : q11EdgeS004G029082E2LogP3 = N3.frac (7257217993796050574645340281384830786554797012693584968293692209) (16735573356008949273666916346684087034269622029134018609697418090001201) := rfl
  have hBridge2 : q11EdgeS004G029082E2LogP2 = N3.frac (3748407335751081064809368115459205272092961) (65427510703501195351343754899397403048411840801) := rfl
  have hBridge3 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt4 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge8 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge10 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge9.trans hBridge8
  have hInt11 : (65427510703501195351343754899397403048411840801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16735573356008949273666916346684087034269622029134018609697418090001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3748407335751081064809368115459205272092961 : Int) * (1936080405290823933969 : Int) * (16735573356008949273666916346684087034269622029134018609697418090001201 : Int) = (7257217993796050574645340281384830786554797012693584968293692209 : Int) * 65427510703501195351343754899397403048411840801 * 255788019077323469840401 := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogP2 * (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (7257217993796050574645340281384830786554797012693584968293692209) (16735573356008949273666916346684087034269622029134018609697418090001201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16735573356008949273666916346684087034269622029134018609697418090001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (16735573356008949273666916346684087034269622029134018609697418090001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7257217993796050574645340281384830786554797012693584968293692209 : Int) * 16735573356008949273666916346684087034269622029134018609697418090001201 = (7257217993796050574645340281384830786554797012693584968293692209 : Int) * 16735573356008949273666916346684087034269622029134018609697418090001201 := rfl
  have hBridge19 : (q11EdgeS004G029082E2LogP2 * (q11EdgeS004G029082E2LogY ^ 2)) = q11EdgeS004G029082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 2 q11EdgeS004G029082E2LogP2 q11EdgeS004G029082E2LogP3 q11EdgeS004G029082E2LogP2_exact hBridge19
theorem q11EdgeS004G029082E2LogP4_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082E2LogP4 := by
  have hBridge1 : q11EdgeS004G029082E2LogP4 = N3.frac (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521) (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601) := rfl
  have hBridge2 : q11EdgeS004G029082E2LogP3 = N3.frac (7257217993796050574645340281384830786554797012693584968293692209) (16735573356008949273666916346684087034269622029134018609697418090001201) := rfl
  have hBridge3 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt4 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge8 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge10 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge9.trans hBridge8
  have hInt11 : (16735573356008949273666916346684087034269622029134018609697418090001201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7257217993796050574645340281384830786554797012693584968293692209 : Int) * (1936080405290823933969 : Int) * (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 : Int) = (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521 : Int) * 16735573356008949273666916346684087034269622029134018609697418090001201 * 255788019077323469840401 := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogP3 * (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521) (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521 : Int) * 4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 = (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521 : Int) * 4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 := rfl
  have hBridge19 : (q11EdgeS004G029082E2LogP3 * (q11EdgeS004G029082E2LogY ^ 2)) = q11EdgeS004G029082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 3 q11EdgeS004G029082E2LogP3 q11EdgeS004G029082E2LogP4 q11EdgeS004G029082E2LogP3_exact hBridge19
theorem q11EdgeS004G029082E2LogP5_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082E2LogP5 := by
  have hBridge1 : q11EdgeS004G029082E2LogP5 = N3.frac (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849) (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001) := rfl
  have hBridge2 : q11EdgeS004G029082E2LogP4 = N3.frac (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521) (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601) := rfl
  have hBridge3 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt4 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge8 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge10 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge9.trans hBridge8
  have hInt11 : (4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14050557554712517770586214407319998097676477863575836745735761380595000346589425747521 : Int) * (1936080405290823933969 : Int) * (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 : Int) = (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849 : Int) * 4280759156856763482637925935005273142316782151968253389982322770374790692081385935741368321601 * 255788019077323469840401 := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogP4 * (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849) (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849 : Int) * 1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 = (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849 : Int) * 1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 := rfl
  have hBridge19 : (q11EdgeS004G029082E2LogP4 * (q11EdgeS004G029082E2LogY ^ 2)) = q11EdgeS004G029082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 4 q11EdgeS004G029082E2LogP4 q11EdgeS004G029082E2LogP5 q11EdgeS004G029082E2LogP4_exact hBridge19
theorem q11EdgeS004G029082E2LogP6_exact : (q11EdgeS004G029082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082E2LogP6 := by
  have hBridge1 : q11EdgeS004G029082E2LogP6 = N3.frac (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681) (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401) := rfl
  have hBridge2 : q11EdgeS004G029082E2LogP5 = N3.frac (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849) (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001) := rfl
  have hBridge3 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hInt4 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge8 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge10 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge9.trans hBridge8
  have hInt11 : (1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27203009165089859486365602450031641190764812418097310365419044252691508322072096428705940693955675769440849 : Int) * (1936080405290823933969 : Int) * (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 : Int) = (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681 : Int) * 1094966904879504949534730333955388163459186623467347332497249353733474761144739980284133962626897205634878632710802001 * 255788019077323469840401 := rfl
  have hBridge15 : (q11EdgeS004G029082E2LogP5 * (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681) (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681 : Int) * 280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 = (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681 : Int) * 280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 := rfl
  have hBridge19 : (q11EdgeS004G029082E2LogP5 * (q11EdgeS004G029082E2LogY ^ 2)) = q11EdgeS004G029082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2LogY ^ 2) 5 q11EdgeS004G029082E2LogP5 q11EdgeS004G029082E2LogP6 q11EdgeS004G029082E2LogP5_exact hBridge19
def q11EdgeS004G029082E2LogPositive : QI := ⟨((-11987559687 : Rat) / 68719476736), ((-191800954989 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082E2LogPositive_exact : logPos q11EdgeS004G029082E2LogArgument q11EdgeS004G029082E2LogK = q11EdgeS004G029082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082E2LogArgument q11EdgeS004G029082E2LogK q11EdgeS004G029082E2LogDown q11EdgeS004G029082E2LogUp q11EdgeS004G029082E2LogY q11EdgeS004G029082E2LogH0 q11EdgeS004G029082E2LogP6 q11EdgeS004G029082E2LogPositive
    q11EdgeS004G029082E2LogDown_exact q11EdgeS004G029082E2LogUp_exact q11EdgeS004G029082E2LogY_exact q11EdgeS004G029082E2LogH0_exact q11EdgeS004G029082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2LogDown = N3.frac (230876993257) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G029082E2LogUp = N3.frac (923507973029) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082E2LogY = N3.frac (-44000913687) (505754900201) := rfl
  have hBridge7 : q11EdgeS004G029082E2LogH0 = N3.frac (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412) (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385) := rfl
  have hBridge8 : q11EdgeS004G029082E2LogP6 = N3.frac (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681) (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (230876993257 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230876993256 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (505754900201 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 505754900200 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-44000913687 : Int) * 1 < (0 : Int) * 505754900201 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44000913686 rfl
  have hBridge16 : q11EdgeS004G029082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082E2LogY) = N3.frac (44000913687) (505754900201) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-44000913687) (505754900201))
  have hInt18 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-44000913687 : Int) * (422630728046432122230928512823520167964602482854947780068340020263982981027011232267398032839573360408950085898660830412 : Int) * (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) = (-18596138186245029938587319374614983574114216319366454611679288193003346103006479846577290147047658949258755751918211027846156649044 : Int) * 505754900201 * 421562258378609405570871178572824442931786850034928723011441001187387783040724892409391575611355424169428273593658770385 := rfl
  have hBridge22 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0) = N3.frac (-18596138186245029938587319374614983574114216319366454611679288193003346103006479846577290147047658949258755751918211027846156649044) (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-18596138186245029938587319374614983574114216319366454611679288193003346103006479846577290147047658949258755751918211027846156649044 : Int) * (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) = (-37192276372490059877174638749229967148228432638732909223358576386006692206012959693154580294095317898517511503836422055692313298088 : Int) * 1 * 213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) = N3.frac (-37192276372490059877174638749229967148228432638732909223358576386006692206012959693154580294095317898517511503836422055692313298088) (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (141651536862048052177753003760270451372502190850605412805770742067859081433060468905205720486583444808612833128024470937175057414840310201132061984822601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (44000913687 : Int) * (52667213009477173156942002684740530362151526925802556320980604601793025159018059059673360641699063008244721042848483737627299681 : Int) * (141651536862048052177753003760270451372502190850605412805770742067859081433060468905205720486583444808612833128024470937175057414840310201132061984822601 : Int) = (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * 505754900201 * 280079415554356645187871275349993297202169545194657202968561736665681681706412435909601312550315540167775753738226845524959741298252181442401 := rfl
  have hBridge32 : ((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) = N3.frac (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847) (141651536862048052177753003760270451372502190850605412805770742067859081433060468905205720486583444808612833128024470937175057414840310201132061984822601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (505754900201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-44000913687 : Int) * (-44000913687 : Int) * (255788019077323469840401 : Int) = (1936080405290823933969 : Int) * 505754900201 * 505754900201 := rfl
  have hBridge37 : (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) = N3.frac (1936080405290823933969) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082E2LogY ^ 2) = (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogY) := pow_two q11EdgeS004G029082E2LogY
  have hBridge39 : (q11EdgeS004G029082E2LogY ^ 2) = N3.frac (1936080405290823933969) (255788019077323469840401) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 255788019077323469840401 - (1936080405290823933969 : Int) * 1) * (255788019077323469840401 : Int) = (253851938672032645906432 : Int) * 1 * 255788019077323469840401 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2)) = N3.frac (253851938672032645906432) (255788019077323469840401) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (141651536862048052177753003760270451372502190850605412805770742067859081433060468905205720486583444808612833128024470937175057414840310201132061984822601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (255788019077323469840401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (140579364811585289823019483205004575064891372032756135443896306037081813774319127088774784645935766009079924384709399505051962957982319545272104315256832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (253851938672032645906432 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * 255788019077323469840401 * (140579364811585289823019483205004575064891372032756135443896306037081813774319127088774784645935766009079924384709399505051962957982319545272104315256832 : Int) = (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * 141651536862048052177753003760270451372502190850605412805770742067859081433060468905205720486583444808612833128024470937175057414840310201132061984822601 * (253851938672032645906432 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))) = N3.frac (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847) (140579364811585289823019483205004575064891372032756135443896306037081813774319127088774784645935766009079924384709399505051962957982319545272104315256832) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (140579364811585289823019483205004575064891372032756135443896306037081813774319127088774784645935766009079924384709399505051962957982319545272104315256832 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * (70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 : Int) = (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * 1 * 140579364811585289823019483205004575064891372032756135443896306037081813774319127088774784645935766009079924384709399505051962957982319545272104315256832 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2)))) = N3.frac (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847) (70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS004G029082E2LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS004G029082E2LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS004G029082E2LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((923507973029 : Int) * 274877906944 - (230876993257 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS004G029082E2LogUp - q11EdgeS004G029082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (923507973028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (230876993257 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (923507973028 : Int) = (1 : Int) * 1099511627776 * (230876993257 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082E2LogUp - q11EdgeS004G029082E2LogDown) / q11EdgeS004G029082E2LogDown) = N3.frac (1) (923507973028) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-37192276372490059877174638749229967148228432638732909223358576386006692206012959693154580294095317898517511503836422055692313298088 : Int) * 70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 - (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * 213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385) * (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) = (-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103 : Int) * 213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 * 70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) = N3.frac (-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103) (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082E2LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103 : Int) * 1 + (0 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) * (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) = (-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 * 1 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogK : Rat) * L2.lo)) = N3.frac (-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103) (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-37192276372490059877174638749229967148228432638732909223358576386006692206012959693154580294095317898517511503836422055692313298088 : Int) * 70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 + (2317405493764848609075358364996190348455632187877494733883423850284569905460573066358955924008623404454550539979768761558161967438563633847 : Int) * 213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385) * (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) = (-4720665730390425540607197354923946351232371256052785133228992450537126453185572707012281568260705039347258938379356099018898294672554519248559658087219913 : Int) * 213207177914781775987655886351726075745659278190019529670799715736726830711648458279208298758451208113149219826588615042514049347385 * 70289682405792644911509741602502287532445686016378067721948153018540906887159563544387392322967883004539962192354699752525981478991159772636052157628416 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) = N3.frac (-4720665730390425540607197354923946351232371256052785133228992450537126453185572707012281568260705039347258938379356099018898294672554519248559658087219913) (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (923507973028 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-4720665730390425540607197354923946351232371256052785133228992450537126453185572707012281568260705039347258938379356099018898294672554519248559658087219913 : Int) * 923507973028 + (1 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) * (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) = (-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 * 923507973028 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogUp - q11EdgeS004G029082E2LogDown) / q11EdgeS004G029082E2LogDown)) = N3.frac (-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193) (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082E2LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193 : Int) * 1 + (0 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) * (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Int) = (-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 * 1 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogUp - q11EdgeS004G029082E2LogDown) / q11EdgeS004G029082E2LogDown)) + ((q11EdgeS004G029082E2LogK : Rat) * L2.hi)) = N3.frac (-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193) (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (-191800954992 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 ≤ (-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23513897042412837077854567119194321131774260800591755948402541835161979143672358295856476759763867932973129331842600749804302324285564375636585028666785792 rfl
  have hInt115 : (-4720665730392209942837396288352934377173418322621095970013658121482216689550291825839486209521801435408745578400786102934682716618954303963487352085282103 : Int) * 1099511627776 < ((-191800954992 : Int)+1) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3547630683817331213076683397769059568217328315713800124547497076976270007884073668732669284578767023774756112213958654918200545126032136828295052020154367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogK : Rat) * L2.lo))) = N3.frac (-191800954992) 1099511627776 := root129_rdn_cert (-191800954992 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((-191800954989 : Int)-1) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 < (-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3571770379229357272966074758949418514261277668697892039085937078029516097395117395192960745004672678586641621670256144250900111220890990077694149113413631 rfl
  have hInt119 : (-4720665730361122569201871236432945387021729456101488319987869252023930087577401881924529295154848396789199887420710794483758682101241511518398099107349193 : Int) * 1099511627776 ≤ (-191800954989 : Int) * 27061527726230168290931250516963380699991589116305556072950038912138249151556431964589146044342634956747885444056559404722502869411596512464880080686940160 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23489757347000811017965175758013962185730311447607664033864101834108733054161314569396185299337962278161243822386303260471602758190705522387185931573526528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogUp - q11EdgeS004G029082E2LogDown) / q11EdgeS004G029082E2LogDown)) + ((q11EdgeS004G029082E2LogK : Rat) * L2.hi))) = N3.frac (-191800954989) 1099511627776 := root129_rup_cert (-191800954989 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082E2LogPositive.lo = N3.frac (-11987559687) (68719476736) := rfl
  have hBridge122 : q11EdgeS004G029082E2LogPositive.hi = N3.frac (-191800954989) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (-191800954992 : Int) * 68719476736 = (-11987559687 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogK : Rat) * L2.lo))) = q11EdgeS004G029082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (-191800954989 : Int) * 1099511627776 = (-191800954989 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082E2LogY * q11EdgeS004G029082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082E2LogY) * q11EdgeS004G029082E2LogP6) / ((1 : Rat) - (q11EdgeS004G029082E2LogY ^ 2))))) + ((q11EdgeS004G029082E2LogUp - q11EdgeS004G029082E2LogDown) / q11EdgeS004G029082E2LogDown)) + ((q11EdgeS004G029082E2LogK : Rat) * L2.hi))) = q11EdgeS004G029082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082E2LogValue : QI := ⟨((-11987559687 : Rat) / 68719476736), ((-191800954989 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082E2LogValue_exact : logI q11EdgeS004G029082E2LogArgument = q11EdgeS004G029082E2LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082E2LogArgument q11EdgeS004G029082E2LogK q11EdgeS004G029082E2LogPositive q11EdgeS004G029082E2LogValue q11EdgeS004G029082E2LogK_exact q11EdgeS004G029082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2LogArgument = N3.frac (127284131675740130986206291283878404520241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (127284131675740130986206291283878404520241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 127284131675740130986206291283878404520240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082E2LogPositive.lo = N3.frac (-11987559687) (68719476736) := rfl
  have hBridge10 : q11EdgeS004G029082E2LogPositive.hi = N3.frac (-191800954989) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082E2LogValue.lo = N3.frac (-11987559687) (68719476736) := rfl
  have hBridge12 : q11EdgeS004G029082E2LogValue.hi = N3.frac (-191800954989) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (-11987559687 : Int) * 68719476736 = (-11987559687 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS004G029082E2LogPositive.lo = q11EdgeS004G029082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (-191800954989 : Int) * 1099511627776 = (-191800954989 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082E2LogPositive.hi = q11EdgeS004G029082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082E2AtanMagnitude : Rat := ((38101277984472883079 : Rat) / 354728662912500000000)
def q11EdgeS004G029082E2AtanReduced : Rat := ((38101277984472883079 : Rat) / 354728662912500000000)
def q11EdgeS004G029082E2AtanRatio : Rat := ((38101277984472883079 : Rat) / 354728662912500000000)
def q11EdgeS004G029082E2AtanDown : Rat := ((118098148125 : Rat) / 1099511627776)
def q11EdgeS004G029082E2AtanUp : Rat := ((59049074063 : Rat) / 549755813888)
def q11EdgeS004G029082E2AtanIndex : Nat := 0
theorem q11EdgeS004G029082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082E2AtanArgument = q11EdgeS004G029082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082E2AtanArgument = N3.frac (-38101277984472883079) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (-38101277984472883079 : Int) * 1 < (0 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38101277984472883078 rfl
  have hBridge6 : q11EdgeS004G029082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS004G029082E2AtanArgument) = N3.frac (38101277984472883079) (354728662912500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-38101277984472883079) (354728662912500000000))
  have hBridge8 : q11EdgeS004G029082E2AtanMagnitude = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (38101277984472883079 : Int) * 354728662912500000000 = (38101277984472883079 : Int) * 354728662912500000000 := rfl
  have hBridge12 : (-q11EdgeS004G029082E2AtanArgument) = q11EdgeS004G029082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS004G029082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082E2AtanMagnitude = q11EdgeS004G029082E2AtanReduced := by
  have hBridge1 : q11EdgeS004G029082E2AtanMagnitude = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt4 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt5 : (38101277984472883079 : Int) * 1 ≤ (1 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316627384928027116921 rfl
  have hBridge6 : q11EdgeS004G029082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082E2AtanReduced = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (38101277984472883079 : Int) * 354728662912500000000 = (38101277984472883079 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082E2AtanMagnitude = q11EdgeS004G029082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082E2AtanIndex_exact : atIdx q11EdgeS004G029082E2AtanReduced = q11EdgeS004G029082E2AtanIndex := by
  have hBridge1 : q11EdgeS004G029082E2AtanReduced = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (38101277984472883079 : Int) * 8 < (1 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 49918439036716935367 rfl
  have hBridge13 : q11EdgeS004G029082E2AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS004G029082E2AtanIndex]
theorem q11EdgeS004G029082E2AtanRatio_exact : (q11EdgeS004G029082E2AtanReduced - (q11EdgeS004G029082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082E2AtanReduced * ((q11EdgeS004G029082E2AtanIndex : Rat) / 4)) = q11EdgeS004G029082E2AtanRatio := by
  have hBridge1 : q11EdgeS004G029082E2AtanReduced = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS004G029082E2AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS004G029082E2AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS004G029082E2AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((38101277984472883079 : Int) * 1 - (0 : Int) * 354728662912500000000) * (354728662912500000000 : Int) = (38101277984472883079 : Int) * 354728662912500000000 * 1 := rfl
  have hBridge16 : (q11EdgeS004G029082E2AtanReduced - ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (38101277984472883079) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38101277984472883079 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 354728662912500000000 * 1 := rfl
  have hBridge22 : (q11EdgeS004G029082E2AtanReduced * ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082E2AtanReduced * ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (38101277984472883079 : Int) * 1 * (354728662912500000000 : Int) = (38101277984472883079 : Int) * 354728662912500000000 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082E2AtanReduced - ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082E2AtanReduced * ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (38101277984472883079) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082E2AtanRatio = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hInt35 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (38101277984472883079 : Int) * 354728662912500000000 = (38101277984472883079 : Int) * 354728662912500000000 := rfl
  have hBridge38 : ((q11EdgeS004G029082E2AtanReduced - ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082E2AtanReduced * ((q11EdgeS004G029082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082E2AtanDown_exact : rdn q11EdgeS004G029082E2AtanRatio = q11EdgeS004G029082E2AtanDown := by
  have hBridge1 : q11EdgeS004G029082E2AtanRatio = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hInt2 : 0 < (354728662912500000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118098148125 : Int) * 354728662912500000000 ≤ (38101277984472883079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230033213460516802304 rfl
  have hInt4 : (38101277984472883079 : Int) * 1099511627776 < ((118098148125 : Int)+1) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 124695449451983197695 rfl
  have hBridge5 : (rdn q11EdgeS004G029082E2AtanRatio) = N3.frac (118098148125) 1099511627776 := root129_rdn_cert (118098148125 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118098148125 : Int) * 1099511627776 = (118098148125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082E2AtanRatio) = q11EdgeS004G029082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082E2AtanUp_exact : rup q11EdgeS004G029082E2AtanRatio = q11EdgeS004G029082E2AtanUp := by
  have hBridge1 : q11EdgeS004G029082E2AtanRatio = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hInt2 : 0 < (354728662912500000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118098148126 : Int)-1) * 354728662912500000000 < (38101277984472883079 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230033213460516802303 rfl
  have hInt4 : (38101277984472883079 : Int) * 1099511627776 ≤ (118098148126 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124695449451983197696 rfl
  have hBridge5 : (rup q11EdgeS004G029082E2AtanRatio) = N3.frac (118098148126) 1099511627776 := root129_rup_cert (118098148126 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082E2AtanUp = N3.frac (59049074063) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118098148126 : Int) * 549755813888 = (59049074063 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082E2AtanRatio) = q11EdgeS004G029082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082E2AtanH0 : Rat := ((198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577 : Rat) / (77 * 2 ^ 400))
def q11EdgeS004G029082E2AtanH1 : Rat := ((163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477 : Rat) / (231 * 2 ^ 320))
def q11EdgeS004G029082E2AtanH2 : Rat := ((134936078994591846127838187841728304458860615815534831484912755462502425877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS004G029082E2AtanH3 : Rat := ((15933623623418228278394699930681290816158516957111 : Rat) / (77 * 2 ^ 160))
def q11EdgeS004G029082E2AtanH4 : Rat := ((13172659462445930952627311 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G029082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082E2AtanP1 : Rat := ((13947172590554441015625 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G029082E2AtanP2 : Rat := ((194523623270713077172100928277307281494140625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G029082E2AtanP3 : Rat := ((2713054546696627454938549822408084677051567901397287845611572265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G029082E2AtanP4 : Rat := ((37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G029082E2AtanP5 : Rat := ((527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G029082E2AtanP6 : Rat := ((7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G029082E2AtanH6_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 6 0 = q11EdgeS004G029082E2AtanH6 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082E2AtanH5_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 5 1 = q11EdgeS004G029082E2AtanH5 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E2AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13947172590554441015625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH6)) = q11EdgeS004G029082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E2AtanDown ^ 2) 5 0 q11EdgeS004G029082E2AtanH6 q11EdgeS004G029082E2AtanH5 q11EdgeS004G029082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a388ef715db47da4 : q11EdgeS004G029082E2AtanH4 = N3.frac (13172659462445930952627311) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanH4_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 4 2 = q11EdgeS004G029082E2AtanH4 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH4 = N3.frac (13172659462445930952627311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a388ef715db47da4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E2AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13947172590554441015625 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13947172590554441015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH5) = N3.frac (-13947172590554441015625) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13947172590554441015625 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13172659462445930952627311 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH5)) = N3.frac (13172659462445930952627311) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13172659462445930952627311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13172659462445930952627311 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH5)) = q11EdgeS004G029082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E2AtanDown ^ 2) 4 1 q11EdgeS004G029082E2AtanH5 q11EdgeS004G029082E2AtanH4 q11EdgeS004G029082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1a40c005f7e9ed79 : q11EdgeS004G029082E2AtanH3 = N3.frac (15933623623418228278394699930681290816158516957111) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanH3_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 3 3 = q11EdgeS004G029082E2AtanH3 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH3 = N3.frac (15933623623418228278394699930681290816158516957111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a40c005f7e9ed79
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E2AtanH4 = N3.frac (13172659462445930952627311) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a388ef715db47da4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13947172590554441015625 : Int) * (13172659462445930952627311 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20413483888814831692261889885403200008105859375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH4) = N3.frac (-20413483888814831692261889885403200008105859375) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20413483888814831692261889885403200008105859375 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15933623623418228278394699930681290816158516957111 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH4)) = N3.frac (15933623623418228278394699930681290816158516957111) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15933623623418228278394699930681290816158516957111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15933623623418228278394699930681290816158516957111 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH4)) = q11EdgeS004G029082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E2AtanDown ^ 2) 3 2 q11EdgeS004G029082E2AtanH4 q11EdgeS004G029082E2AtanH3 q11EdgeS004G029082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_71a2a7320c42e08d : q11EdgeS004G029082E2AtanH2 = N3.frac (134936078994591846127838187841728304458860615815534831484912755462502425877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanH2_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 2 4 = q11EdgeS004G029082E2AtanH2 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH2 = N3.frac (134936078994591846127838187841728304458860615815534831484912755462502425877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71a2a7320c42e08d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E2AtanH3 = N3.frac (15933623623418228278394699930681290816158516957111) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a40c005f7e9ed79
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13947172590554441015625 : Int) * (15933623623418228278394699930681290816158516957111 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-222228998668749450015143943095284251971128848777565658090184407405859375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH3) = N3.frac (-222228998668749450015143943095284251971128848777565658090184407405859375) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-222228998668749450015143943095284251971128848777565658090184407405859375 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134936078994591846127838187841728304458860615815534831484912755462502425877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH3)) = N3.frac (134936078994591846127838187841728304458860615815534831484912755462502425877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134936078994591846127838187841728304458860615815534831484912755462502425877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134936078994591846127838187841728304458860615815534831484912755462502425877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH3)) = q11EdgeS004G029082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E2AtanDown ^ 2) 2 3 q11EdgeS004G029082E2AtanH3 q11EdgeS004G029082E2AtanH2 q11EdgeS004G029082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_804b2525fce27fca : q11EdgeS004G029082E2AtanH1 = N3.frac (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanH1_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 1 5 = q11EdgeS004G029082E2AtanH1 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH1 = N3.frac (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_804b2525fce27fca
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E2AtanH2 = N3.frac (134936078994591846127838187841728304458860615815534831484912755462502425877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_71a2a7320c42e08d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13947172590554441015625 : Int) * (134936078994591846127838187841728304458860615815534831484912755462502425877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-376395356486052050246779828294177318925684586282485558747944450229808972400669644607454032265625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH2) = N3.frac (-376395356486052050246779828294177318925684586282485558747944450229808972400669644607454032265625) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-376395356486052050246779828294177318925684586282485558747944450229808972400669644607454032265625 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH2)) = N3.frac (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH2)) = q11EdgeS004G029082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E2AtanDown ^ 2) 1 4 q11EdgeS004G029082E2AtanH2 q11EdgeS004G029082E2AtanH1 q11EdgeS004G029082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_097fd0a913e75880 : q11EdgeS004G029082E2AtanH0 = N3.frac (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanH0_exact : hsum (-q11EdgeS004G029082E2AtanDown ^ 2) 0 6 = q11EdgeS004G029082E2AtanH0 := by
  have hBridge1 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge8 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (-13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E2AtanH0 = N3.frac (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_097fd0a913e75880
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E2AtanH1 = N3.frac (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_804b2525fce27fca
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13947172590554441015625 : Int) * (163341815696451920193676331890172980867631194462614806609678370451621491967907313417945718597319477 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-759385498257649794588960798937175613757110765702374714540147008849518077499164683766025350428566157135917897076824609375 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH1) = N3.frac (-759385498257649794588960798937175613757110765702374714540147008849518077499164683766025350428566157135917897076824609375) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-759385498257649794588960798937175613757110765702374714540147008849518077499164683766025350428566157135917897076824609375 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH1)) = N3.frac (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082E2AtanDown ^ 2)) * q11EdgeS004G029082E2AtanH1)) = q11EdgeS004G029082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E2AtanDown ^ 2) 0 5 q11EdgeS004G029082E2AtanH1 q11EdgeS004G029082E2AtanH0 q11EdgeS004G029082E2AtanH1_exact hBridge33
theorem q11EdgeS004G029082E2AtanP0_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082E2AtanP0 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a7bef6f8a113a692 : q11EdgeS004G029082E2AtanP1 = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanP1_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082E2AtanP1 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP1 = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7bef6f8a113a692
  have hBridge2 : q11EdgeS004G029082E2AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge10 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13947172590554441015625 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2AtanP0 * (q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13947172590554441015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13947172590554441015625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E2AtanP0 * (q11EdgeS004G029082E2AtanDown ^ 2)) = q11EdgeS004G029082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2AtanDown ^ 2) 0 q11EdgeS004G029082E2AtanP0 q11EdgeS004G029082E2AtanP1 q11EdgeS004G029082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1ba7994b01bd1ea7 : q11EdgeS004G029082E2AtanP2 = N3.frac (194523623270713077172100928277307281494140625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanP2_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082E2AtanP2 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP2 = N3.frac (194523623270713077172100928277307281494140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ba7994b01bd1ea7
  have hBridge2 : q11EdgeS004G029082E2AtanP1 = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a7bef6f8a113a692
  have hBridge3 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge10 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13947172590554441015625 : Int) * (13947172590554441015625 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (194523623270713077172100928277307281494140625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2AtanP1 * (q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (194523623270713077172100928277307281494140625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194523623270713077172100928277307281494140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (194523623270713077172100928277307281494140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E2AtanP1 * (q11EdgeS004G029082E2AtanDown ^ 2)) = q11EdgeS004G029082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2AtanDown ^ 2) 1 q11EdgeS004G029082E2AtanP1 q11EdgeS004G029082E2AtanP2 q11EdgeS004G029082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5722cfe111ff94b6 : q11EdgeS004G029082E2AtanP3 = N3.frac (2713054546696627454938549822408084677051567901397287845611572265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanP3_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082E2AtanP3 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP3 = N3.frac (2713054546696627454938549822408084677051567901397287845611572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5722cfe111ff94b6
  have hBridge2 : q11EdgeS004G029082E2AtanP2 = N3.frac (194523623270713077172100928277307281494140625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1ba7994b01bd1ea7
  have hBridge3 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge10 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194523623270713077172100928277307281494140625 : Int) * (13947172590554441015625 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2713054546696627454938549822408084677051567901397287845611572265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2AtanP2 * (q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (2713054546696627454938549822408084677051567901397287845611572265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2713054546696627454938549822408084677051567901397287845611572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2713054546696627454938549822408084677051567901397287845611572265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E2AtanP2 * (q11EdgeS004G029082E2AtanDown ^ 2)) = q11EdgeS004G029082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2AtanDown ^ 2) 2 q11EdgeS004G029082E2AtanP2 q11EdgeS004G029082E2AtanP3 q11EdgeS004G029082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c1a9a12ec5b9c104 : q11EdgeS004G029082E2AtanP4 = N3.frac (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanP4_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082E2AtanP4 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP4 = N3.frac (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1a9a12ec5b9c104
  have hBridge2 : q11EdgeS004G029082E2AtanP3 = N3.frac (2713054546696627454938549822408084677051567901397287845611572265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5722cfe111ff94b6
  have hBridge3 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge10 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2713054546696627454938549822408084677051567901397287845611572265625 : Int) * (13947172590554441015625 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2AtanP3 * (q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E2AtanP3 * (q11EdgeS004G029082E2AtanDown ^ 2)) = q11EdgeS004G029082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2AtanDown ^ 2) 3 q11EdgeS004G029082E2AtanP3 q11EdgeS004G029082E2AtanP4 q11EdgeS004G029082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_f85adedf0ceee022 : q11EdgeS004G029082E2AtanP5 = N3.frac (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanP5_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082E2AtanP5 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP5 = N3.frac (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f85adedf0ceee022
  have hBridge2 : q11EdgeS004G029082E2AtanP4 = N3.frac (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c1a9a12ec5b9c104
  have hBridge3 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge10 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (37839440010366306203276904332317794887673231702447547178403234619670547544956207275390625 : Int) * (13947172590554441015625 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2AtanP4 * (q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E2AtanP4 * (q11EdgeS004G029082E2AtanDown ^ 2)) = q11EdgeS004G029082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2AtanDown ^ 2) 4 q11EdgeS004G029082E2AtanP4 q11EdgeS004G029082E2AtanP5 q11EdgeS004G029082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8a273afa36fd09ca : q11EdgeS004G029082E2AtanP6 = N3.frac (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanP6_exact : (q11EdgeS004G029082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082E2AtanP6 := by
  have hBridge1 : q11EdgeS004G029082E2AtanP6 = N3.frac (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8a273afa36fd09ca
  have hBridge2 : q11EdgeS004G029082E2AtanP5 = N3.frac (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f85adedf0ceee022
  have hBridge3 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118098148125 : Int) * (118098148125 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13947172590554441015625 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E2AtanDown ^ 2) = (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanDown) := pow_two q11EdgeS004G029082E2AtanDown
  have hBridge10 : (q11EdgeS004G029082E2AtanDown ^ 2) = N3.frac (13947172590554441015625) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (527753200554509999287919363623379584567714466784877445297588399710692128017620305845412076450884342193603515625 : Int) * (13947172590554441015625 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E2AtanP5 * (q11EdgeS004G029082E2AtanDown ^ 2)) = N3.frac (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E2AtanP5 * (q11EdgeS004G029082E2AtanDown ^ 2)) = q11EdgeS004G029082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E2AtanDown ^ 2) 5 q11EdgeS004G029082E2AtanP5 q11EdgeS004G029082E2AtanP6 q11EdgeS004G029082E2AtanP5_exact hBridge19
def q11EdgeS004G029082E2AtanSeries : QI := ⟨((367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Rat) / (1001 * 2 ^ 520)), ((367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G029082E2AtanShifted : QI := ⟨((367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Rat) / (1001 * 2 ^ 520)), ((367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G029082E2AtanPositive : QI := ⟨((367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Rat) / (1001 * 2 ^ 520)), ((367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS004G029082E2AtanValue : QI := ⟨((-117647106737 : Rat) / 1099511627776), ((-117647106735 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_dc2fc6b3df0da4cc : q11EdgeS004G029082E2AtanSeries.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_977cbda700906cda : q11EdgeS004G029082E2AtanSeries.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanSeries_exact : atser q11EdgeS004G029082E2AtanRatio = q11EdgeS004G029082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082E2AtanRatio q11EdgeS004G029082E2AtanDown q11EdgeS004G029082E2AtanUp q11EdgeS004G029082E2AtanH0 q11EdgeS004G029082E2AtanP6 q11EdgeS004G029082E2AtanSeries
    q11EdgeS004G029082E2AtanDown_exact q11EdgeS004G029082E2AtanUp_exact q11EdgeS004G029082E2AtanH0_exact q11EdgeS004G029082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2AtanDown = N3.frac (118098148125) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082E2AtanUp = N3.frac (59049074063) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082E2AtanH0 = N3.frac (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_097fd0a913e75880
  have hBridge7 : q11EdgeS004G029082E2AtanP6 = N3.frac (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_8a273afa36fd09ca
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118098148125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118098148125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082E2AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (118098148125 : Int) * (198073855114434311608916815445294738709630235282147835773420623444780348817797607302716666852142046863428626344824732380577 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (23392155480994252157972265141261705886413082890329696277317602725511517392773430463506814636810548924017885559436388571844866418968125 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanH0) = N3.frac (23392155480994252157972265141261705886413082890329696277317602725511517392773430463506814636810548924017885559436388571844866418968125) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118098148125 : Int) * (7360664973351242683464175303637654863808864466951122317112962100708879470514939566344330010199311974616875886567868292331695556640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) = N3.frac (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) / (13 : Rat)) = N3.frac (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((23392155480994252157972265141261705886413082890329696277317602725511517392773430463506814636810548924017885559436388571844866418968125 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanH0) - ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) / (13 : Rat))) = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((23392155480994252157972265141261705886413082890329696277317602725511517392773430463506814636810548924017885559436388571844866418968125 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (869280902321334236084574663139966615433725977506042810541399820527028415211644902931555950298401106351390048576632807453279383480548858642578125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (367631949586446548378744169923717474573641193998479981061641354710015788503308579650591377853842083593363318966918240532469948882226005480723758123795278835625 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanH0) + ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) / (13 : Rat))) = N3.frac (367631949586446548378744169923717474573641193998479981061641354710015788503308579650591377853842083593363318966918240532469948882226005480723758123795278835625) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((59049074063 : Int) * 1099511627776 - (118098148125 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS004G029082E2AtanUp - q11EdgeS004G029082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((367631949586446548378744169923717474573641193998479981061641354710015788503308579650591377853842083593363318966918240532469948882226005480723758123795278835625 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanH0) + ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G029082E2AtanUp - q11EdgeS004G029082E2AtanDown)) = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082E2AtanSeries.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc2fc6b3df0da4cc
  have hBridge52 : q11EdgeS004G029082E2AtanSeries.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_977cbda700906cda
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanH0) - ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) / (13 : Rat))) = q11EdgeS004G029082E2AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanH0) + ((q11EdgeS004G029082E2AtanDown * q11EdgeS004G029082E2AtanP6) / (13 : Rat))) + (q11EdgeS004G029082E2AtanUp - q11EdgeS004G029082E2AtanDown)) = q11EdgeS004G029082E2AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_87a9eda0e4dc533b : q11EdgeS004G029082E2AtanShifted.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9d1f4799b77032de : q11EdgeS004G029082E2AtanShifted.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanShifted_exact : atanS q11EdgeS004G029082E2AtanReduced = q11EdgeS004G029082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082E2AtanReduced q11EdgeS004G029082E2AtanRatio q11EdgeS004G029082E2AtanIndex q11EdgeS004G029082E2AtanSeries q11EdgeS004G029082E2AtanShifted
    q11EdgeS004G029082E2AtanIndex_exact q11EdgeS004G029082E2AtanRatio_exact q11EdgeS004G029082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2AtanSeries.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dc2fc6b3df0da4cc
  have hBridge5 : q11EdgeS004G029082E2AtanSeries.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_977cbda700906cda
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS004G029082E2AtanSeries.lo) = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS004G029082E2AtanSeries.hi) = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS004G029082E2AtanShifted.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87a9eda0e4dc533b
  have hBridge17 : q11EdgeS004G029082E2AtanShifted.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d1f4799b77032de
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS004G029082E2AtanSeries.lo) = q11EdgeS004G029082E2AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS004G029082E2AtanSeries.hi) = q11EdgeS004G029082E2AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS004G029082E2AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_2bde244fb04d974c : q11EdgeS004G029082E2AtanPositive.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4b703cf20125fb33 : q11EdgeS004G029082E2AtanPositive.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G029082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E2AtanPositive_exact : atanP q11EdgeS004G029082E2AtanMagnitude = q11EdgeS004G029082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082E2AtanMagnitude q11EdgeS004G029082E2AtanReduced q11EdgeS004G029082E2AtanShifted q11EdgeS004G029082E2AtanPositive
    q11EdgeS004G029082E2AtanReduced_exact q11EdgeS004G029082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2AtanMagnitude = N3.frac (38101277984472883079) (354728662912500000000) := rfl
  have hInt5 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (38101277984472883079 : Int) * 1 ≤ (1 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 316627384928027116921 rfl
  have hBridge8 : q11EdgeS004G029082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082E2AtanShifted.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_87a9eda0e4dc533b
  have hBridge10 : q11EdgeS004G029082E2AtanShifted.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9d1f4799b77032de
  have hBridge11 : q11EdgeS004G029082E2AtanPositive.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bde244fb04d974c
  have hBridge12 : q11EdgeS004G029082E2AtanPositive.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b703cf20125fb33
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt15 : (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS004G029082E2AtanShifted.lo = q11EdgeS004G029082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS004G029082E2AtanShifted.hi = q11EdgeS004G029082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS004G029082E2AtanValue_exact : atanI q11EdgeS004G029082E2AtanArgument = q11EdgeS004G029082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082E2AtanArgument q11EdgeS004G029082E2AtanMagnitude q11EdgeS004G029082E2AtanPositive q11EdgeS004G029082E2AtanValue
    q11EdgeS004G029082E2AtanMagnitude_exact q11EdgeS004G029082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2AtanArgument = N3.frac (-38101277984472883079) (354728662912500000000) := rfl
  have hInt5 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt6 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt7 : (-38101277984472883079 : Int) * 1 < (0 : Int) * 354728662912500000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38101277984472883078 rfl
  have hBridge8 : q11EdgeS004G029082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082E2AtanPositive.lo = N3.frac (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2bde244fb04d974c
  have hBridge10 : q11EdgeS004G029082E2AtanPositive.hi = N3.frac (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4b703cf20125fb33
  have hBridge11 : (-q11EdgeS004G029082E2AtanPositive.hi) = N3.frac (-367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801) (((1001 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((1001 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (-117647106737 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) ≤ (-367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 477446430506991888158483253533567663179100574400809653454551883990329807239441090802600062658527173201637571728439585913988153324105452685530801471805441703936 rfl
  have hInt14 : (-367631949589571418677610478147330453400664153470534327802448990832025804619893576761149963239582510002529874430049227290522476911744348904378725697386875301801 : Int) * 1099511627776 < ((-117647106737 : Int)+1) * ((1001 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2958384798388378274189958096406669642064251793320914703947377077332034556051085763284741037492530831564499232122996583533591401669752727542662499687897644400639 rfl
  have hBridge15 : (rdn (-q11EdgeS004G029082E2AtanPositive.hi)) = N3.frac (-117647106737) 1099511627776 := root129_rdn_cert (-117647106737 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS004G029082E2AtanPositive.lo) = N3.frac (-367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375) (((1001 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((1001 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt18 : ((-117647106735 : Int)-1) * ((1001 * 2 ^ 520 : Nat) : Int) < (-367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 624637237332503608649627510893306923520406926282376160744738223220147126975529528965606426631795260421322301069259898413988153324105452685530801471805441703935 rfl
  have hInt19 : (-367631949586312679119786684451360450075517639139703187261105424117192412930947417274648784538790623977017365196540126464989147429878200455667753599564321804375 : Int) * 1099511627776 ≤ (-117647106735 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2811193991562866553698813839046930381722945441439348196657190738102217236314997325121734673519262744344814502782176271033591401669752727542662499687897644400640 rfl
  have hBridge20 : (rup (-q11EdgeS004G029082E2AtanPositive.lo)) = N3.frac (-117647106735) 1099511627776 := root129_rup_cert (-117647106735 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS004G029082E2AtanValue.lo = N3.frac (-117647106737) (1099511627776) := rfl
  have hBridge22 : q11EdgeS004G029082E2AtanValue.hi = N3.frac (-117647106735) (1099511627776) := rfl
  have hInt23 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-117647106737 : Int) * 1099511627776 = (-117647106737 : Int) * 1099511627776 := rfl
  have hBridge26 : (rdn (-q11EdgeS004G029082E2AtanPositive.hi)) = q11EdgeS004G029082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (-117647106735 : Int) * 1099511627776 = (-117647106735 : Int) * 1099511627776 := rfl
  have hBridge30 : (rup (-q11EdgeS004G029082E2AtanPositive.lo)) = q11EdgeS004G029082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS004G029082E2 : EV := ⟨⟨((4898642889 : Rat) / 549755813888), ((9797285781 : Rat) / 1099511627776)⟩, ⟨((-11987559687 : Rat) / 137438953472), ((-191800954989 : Rat) / 2199023255552)⟩, ⟨((-117647106737 : Rat) / 1099511627776), ((-117647106735 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082E2AtU_exact : edge q11EdgeS004G029082E2U q11EdgeS004G029082Y = q11EdgeS004G029082E2 := by
  refine q11Edge082_exact q11EdgeS004G029082E2U q11EdgeS004G029082Y q11EdgeS004G029082E2LogArgument q11EdgeS004G029082E2AtanArgument q11EdgeS004G029082E2LogValue q11EdgeS004G029082E2AtanValue q11EdgeS004G029082E2
    q11EdgeS004G029082E2LogArgument_exact q11EdgeS004G029082E2AtanArgument_exact q11EdgeS004G029082E2LogValue_exact q11EdgeS004G029082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E2U = N3.frac (-38101277984472883079) (389284149374231645000) := rfl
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
  have hInt16 : 0 < (389284149374231645000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 389284149374231644999 rfl
  have hInt17 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt18 : (-38101277984472883079 : Int) * 1 < (0 : Int) * 389284149374231645000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38101277984472883078 rfl
  have hBridge19 : q11EdgeS004G029082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082E2LogValue.lo = N3.frac (-11987559687) (68719476736) := rfl
  have hBridge25 : q11EdgeS004G029082E2LogValue.hi = N3.frac (-191800954989) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (-11987559687 : Int) * (137438953472 : Int) = (-11987559687 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) = N3.frac (-11987559687) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (-191800954989 : Int) * (2199023255552 : Int) = (-191800954989 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) = N3.frac (-191800954989) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082E2AtanValue.lo = N3.frac (-117647106737) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082E2AtanValue.hi = N3.frac (-117647106735) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((-191800954989 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2390824210541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) - (1 : Rat)) = N3.frac (-2390824210541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (-38101277984472883079 : Int) * (-2390824210541 : Int) * (856044897491713935566480343040000 : Int) = (91093457857830564343372372335739 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) - (1 : Rat))) = N3.frac (91093457857830564343372372335739) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (-117647106737 : Int) * (2675140304661606048645251072 : Int) = (-260830005427126129946953125 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.lo) = N3.frac (-260830005427126129946953125) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((91093457857830564343372372335739 : Int) * 2675140304661606048645251072 + (-260830005427126129946953125 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (7627856121150202760347372335739 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.lo)) = N3.frac (7627856121150202760347372335739) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((-11987559687 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-149426513159 : Int) * 137438953472 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) - (1 : Rat)) = N3.frac (-149426513159) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (53502806093232120972905021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (-38101277984472883079 : Int) * (-149426513159 : Int) * (53502806093232120972905021440000 : Int) = (5693341116121554261082861936561 : Int) * 389284149374231645000 * 137438953472 := rfl
  have hBridge67 : (q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) - (1 : Rat))) = N3.frac (5693341116121554261082861936561) (53502806093232120972905021440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (-117647106735 : Int) * (2675140304661606048645251072 : Int) = (-260830005422692021660546875 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.hi) = N3.frac (-260830005422692021660546875) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (53502806093232120972905021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (53502806093232120972905021440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((5693341116121554261082861936561 : Int) * 2675140304661606048645251072 + (-260830005422692021660546875 : Int) * 53502806093232120972905021440000) * (53502806093232120972905021440000 : Int) = (476741007667713827871924436561 : Int) * 53502806093232120972905021440000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.hi)) = N3.frac (476741007667713827871924436561) (53502806093232120972905021440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (9797285778 : Int) * 856044897491713935566480343040000 ≤ (7627856121150202760347372335739 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 681948084652101545690385784766464 rfl
  have hInt80 : (7627856121150202760347372335739 : Int) * 1099511627776 < ((9797285778 : Int)+1) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 174096812839612389876094558273535 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.lo))) = N3.frac (9797285778) 1099511627776 := root129_rdn_cert (9797285778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (53502806093232120972905021440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((9797285781 : Int)-1) * 53502806093232120972905021440000 < (476741007667713827871924436561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40978115156921383448149634318335 rfl
  have hInt84 : (476741007667713827871924436561 : Int) * 1099511627776 ≤ (9797285781 : Int) * 53502806093232120972905021440000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12524690936310737524755387121664 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.hi))) = N3.frac (9797285781) 1099511627776 := root129_rup_cert (9797285781 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082E2.g.lo = N3.frac (4898642889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (9797285778 : Int) * 549755813888 = (4898642889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.lo))) = q11EdgeS004G029082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082E2.g.hi = N3.frac (9797285781) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9797285781 : Int) * 1099511627776 = (9797285781 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E2AtanValue.hi))) = q11EdgeS004G029082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082E2.l.lo = N3.frac (-11987559687) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (-11987559687 : Int) * 137438953472 = (-11987559687 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.lo) = q11EdgeS004G029082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082E2.l.hi = N3.frac (-191800954989) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (-191800954989 : Int) * 2199023255552 = (-191800954989 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E2LogValue.hi) = q11EdgeS004G029082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082E2.a.lo = N3.frac (-117647106737) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (-117647106737 : Int) * 1099511627776 = (-117647106737 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082E2AtanValue.lo = q11EdgeS004G029082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082E2.a.hi = N3.frac (-117647106735) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (-117647106735 : Int) * 1099511627776 = (-117647106735 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082E2AtanValue.hi = q11EdgeS004G029082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082E2_exact : edge (q11EdgeS004G029082X - 2) q11EdgeS004G029082Y = q11EdgeS004G029082E2 := by
  rw [q11EdgeS004G029082E2U_exact]
  exact q11EdgeS004G029082E2AtU_exact

end Li2Lean.P0.Q11Data
end
