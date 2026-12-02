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
def q11EdgeS004G029082F01U : Rat := ((1324393244825337874421 : Rat) / 389284149374231645000)
def q11EdgeS004G029082F01LogArgument : Rat := ((1879849891230677399464824480401774366085241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082F01AtanArgument : Rat := ((1324393244825337874421 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082F01U_exact : q11EdgeS004G029082X + frequencyEdge 1 = q11EdgeS004G029082F01U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 2 + (3 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (1324393244825337874421 : Int) * 389284149374231645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G029082X + frequencyEdge 1) = N3.frac (1324393244825337874421) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082F01U = N3.frac (1324393244825337874421) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1324393244825337874421 : Int) * 389284149374231645000 = (1324393244825337874421 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X + frequencyEdge 1) = q11EdgeS004G029082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082F01LogArgument_exact : q11EdgeS004G029082F01U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082F01LogArgument := by
  have hBridge1 : q11EdgeS004G029082F01U = N3.frac (1324393244825337874421) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1324393244825337874421 : Int) * (1324393244825337874421 : Int) * (151542148954019096045439534119406025000000 : Int) = (1754017466938987346482168230401774366085241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082F01U * q11EdgeS004G029082F01U) = N3.frac (1754017466938987346482168230401774366085241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01U ^ 2) = (q11EdgeS004G029082F01U * q11EdgeS004G029082F01U) := pow_two q11EdgeS004G029082F01U
  have hBridge8 : (q11EdgeS004G029082F01U ^ 2) = N3.frac (1754017466938987346482168230401774366085241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((1754017466938987346482168230401774366085241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (1879849891230677399464824480401774366085241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082F01U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (1879849891230677399464824480401774366085241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082F01LogArgument = N3.frac (1879849891230677399464824480401774366085241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1879849891230677399464824480401774366085241 : Int) * 151542148954019096045439534119406025000000 = (1879849891230677399464824480401774366085241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082F01U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082F01AtanArgument_exact : q11EdgeS004G029082F01U / q11EdgeS004G029082Y = q11EdgeS004G029082F01AtanArgument := by
  have hBridge1 : q11EdgeS004G029082F01U = N3.frac (1324393244825337874421) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1324393244825337874421 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (1324393244825337874421 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082F01U / q11EdgeS004G029082Y) = N3.frac (1324393244825337874421) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082F01AtanArgument = N3.frac (1324393244825337874421) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1324393244825337874421 : Int) * 354728662912500000000 = (1324393244825337874421 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082F01U / q11EdgeS004G029082Y) = q11EdgeS004G029082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082F01LogK : Int := 4
def q11EdgeS004G029082F01LogDown : Rat := ((852451293315 : Rat) / 1099511627776)
def q11EdgeS004G029082F01LogUp : Rat := ((213112823329 : Rat) / 274877906944)
def q11EdgeS004G029082F01LogY : Rat := ((-247060334461 : Rat) / 1951962921091)
theorem q11EdgeS004G029082F01LogK_exact : logRed q11EdgeS004G029082F01LogArgument = q11EdgeS004G029082F01LogK := by
  have hBridge1 : q11EdgeS004G029082F01LogArgument = N3.frac (1879849891230677399464824480401774366085241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (44317906503358491589241069255143504308361 : Int) * 1879849891230677399464824480401774366085241 + (-549754720353002318615640442254457611222195 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082F01LogArgument.num = (1879849891230677399464824480401774366085241 : Int) ∧ q11EdgeS004G029082F01LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (44317906503358491589241069255143504308361) (-549754720353002318615640442254457611222195) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 1879849891230677399464824480401774366085241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1879849891230677399464824480401774366085241 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1879849891230677399464824480401774366085241 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2424674383264305536727032545910496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1879849891230677399464824480401774366085241 : Int) * 1 * (2424674383264305536727032545910496400000000 : Int) = (1879849891230677399464824480401774366085241 : Int) * 151542148954019096045439534119406025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082F01LogArgument / pow2z (4 : Int)) = N3.frac (1879849891230677399464824480401774366085241) (2424674383264305536727032545910496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (2424674383264305536727032545910496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2424674383264305536727032545910496399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (1879849891230677399464824480401774366085241 : Int) * 3 ≤ (4 : Int) * 2424674383264305536727032545910496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4059147859365189948513656742436662501744277 rfl
  have hBridge42 : (q11EdgeS004G029082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (2424674383264305536727032545910496400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2424674383264305536727032545910496399999999 rfl
  have hInt45 : (2 : Int) * 2424674383264305536727032545910496400000000 ≤ (1879849891230677399464824480401774366085241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 790200907163421124940408349384330298255723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (140 : Int) - 136 = 4 := rfl
  have he : (Nat.log2 q11EdgeS004G029082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1879849891230677399464824480401774366085241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS004G029082F01LogDown_exact : rdn (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK) = q11EdgeS004G029082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogArgument = N3.frac (1879849891230677399464824480401774366085241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2424674383264305536727032545910496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1879849891230677399464824480401774366085241 : Int) * 1 * (2424674383264305536727032545910496400000000 : Int) = (1879849891230677399464824480401774366085241 : Int) * 151542148954019096045439534119406025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK) = N3.frac (1879849891230677399464824480401774366085241) (2424674383264305536727032545910496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2424674383264305536727032545910496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (852451293315 : Int) * 2424674383264305536727032545910496400000000 ≤ (1879849891230677399464824480401774366085241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 171409134429629817188573319402294679254016 rfl
  have hInt18 : (1879849891230677399464824480401774366085241 : Int) * 1099511627776 < ((852451293315 : Int)+1) * 2424674383264305536727032545910496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2253265248834675719538459226508201720745983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK)) = N3.frac (852451293315) 1099511627776 := root129_rdn_cert (852451293315 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F01LogDown = N3.frac (852451293315) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (852451293315 : Int) * 1099511627776 = (852451293315 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK)) = q11EdgeS004G029082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F01LogUp_exact : rup (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK) = q11EdgeS004G029082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS004G029082F01LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogArgument = N3.frac (1879849891230677399464824480401774366085241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2424674383264305536727032545910496400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1879849891230677399464824480401774366085241 : Int) * 1 * (2424674383264305536727032545910496400000000 : Int) = (1879849891230677399464824480401774366085241 : Int) * 151542148954019096045439534119406025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK) = N3.frac (1879849891230677399464824480401774366085241) (2424674383264305536727032545910496400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (2424674383264305536727032545910496400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((852451293316 : Int)-1) * 2424674383264305536727032545910496400000000 < (1879849891230677399464824480401774366085241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 171409134429629817188573319402294679254015 rfl
  have hInt18 : (1879849891230677399464824480401774366085241 : Int) * 1099511627776 ≤ (852451293316 : Int) * 2424674383264305536727032545910496400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2253265248834675719538459226508201720745984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK)) = N3.frac (852451293316) 1099511627776 := root129_rup_cert (852451293316 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F01LogUp = N3.frac (213112823329) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (852451293316 : Int) * 274877906944 = (213112823329 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082F01LogArgument / pow2z q11EdgeS004G029082F01LogK)) = q11EdgeS004G029082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F01LogY_exact : logCoordinate q11EdgeS004G029082F01LogDown = q11EdgeS004G029082F01LogY := by
  have hBridge1 : q11EdgeS004G029082F01LogDown = N3.frac (852451293315) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((852451293315 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-247060334461 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082F01LogDown - (1 : Rat)) = N3.frac (-247060334461) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((852451293315 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1951962921091 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082F01LogDown + (1 : Rat)) = N3.frac (1951962921091) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-247060334461 : Int) * 1099511627776 * (1951962921091 : Int) = (-247060334461 : Int) * 1099511627776 * (1951962921091 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082F01LogDown - (1 : Rat)) / (q11EdgeS004G029082F01LogDown + (1 : Rat))) = N3.frac (-247060334461) (1951962921091) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082F01LogDown = ((q11EdgeS004G029082F01LogDown - (1 : Rat)) / (q11EdgeS004G029082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082F01LogDown = N3.frac (-247060334461) (1951962921091) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt23 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-247060334461 : Int) * 1951962921091 = (-247060334461 : Int) * 1951962921091 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082F01LogDown = q11EdgeS004G029082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082F01LogH0 : Rat := ((2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148 : Rat) / 2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465)
def q11EdgeS004G029082F01LogH1 : Rat := ((245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723 : Rat) / 730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265)
def q11EdgeS004G029082F01LogH2 : Rat := ((38776266497435074762759705274726448354361702409024520477892173829167602163808 : Rat) / 191660501868657280016610731952634394235076476460080768274916227734751866412065)
def q11EdgeS004G029082F01LogH3 : Rat := ((1455356459177956996002896231992988994271631359120799 : Rat) / 10060498237934240988973883671408406789819268390299973)
def q11EdgeS004G029082F01LogH4 : Rat := ((42461100978231035076377780 : Rat) / 377205765286096839770397819)
def q11EdgeS004G029082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F01LogP1 : Rat := ((61038808863981184160521 : Rat) / 3810159245314109492630281)
def q11EdgeS004G029082F01LogP2 : Rat := ((3725736187533627977636851581352103299494991441 : Rat) / 14517313474652584399673713811556142553851758138961)
def q11EdgeS004G029082F01LogP3 : Rat := ((227414499028483074845412915891945461581148861807052609003281665100761 : Rat) / 55313276152570643583437440678970965147208218314597624321765145089394478041)
def q11EdgeS004G029082F01LogP4 : Rat := ((13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481 : Rat) / 210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521)
def q11EdgeS004G029082F01LogP5 : Rat := ((847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601 : Rat) / 803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401)
def q11EdgeS004G029082F01LogP6 : Rat := ((51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121 : Rat) / 3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681)
theorem q11EdgeS004G029082F01LogH6_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 6 0 = q11EdgeS004G029082F01LogH6 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082F01LogH5_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 5 1 = q11EdgeS004G029082F01LogH5 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61038808863981184160521 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3810159245314109492630281 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH6)) = q11EdgeS004G029082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 5 0 q11EdgeS004G029082F01LogH6 q11EdgeS004G029082F01LogH5 q11EdgeS004G029082F01LogH6_exact hBridge32
theorem q11EdgeS004G029082F01LogH4_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 4 2 = q11EdgeS004G029082F01LogH4 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH4 = N3.frac (42461100978231035076377780) (377205765286096839770397819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (41911751698455204418933091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61038808863981184160521 : Int) * (1 : Int) * (41911751698455204418933091 : Int) = (61038808863981184160521 : Int) * 3810159245314109492630281 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH5) = N3.frac (61038808863981184160521) (41911751698455204418933091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41911751698455204418933091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377205765286096839770397819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 41911751698455204418933091 + (61038808863981184160521 : Int) * 9) * (377205765286096839770397819 : Int) = (42461100978231035076377780 : Int) * 9 * 41911751698455204418933091 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH5)) = N3.frac (42461100978231035076377780) (377205765286096839770397819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377205765286096839770397819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377205765286096839770397819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42461100978231035076377780 : Int) * 377205765286096839770397819 = (42461100978231035076377780 : Int) * 377205765286096839770397819 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH5)) = q11EdgeS004G029082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 4 1 q11EdgeS004G029082F01LogH5 q11EdgeS004G029082F01LogH4 q11EdgeS004G029082F01LogH5_exact hBridge32
theorem q11EdgeS004G029082F01LogH3_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 3 3 = q11EdgeS004G029082F01LogH3 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH3 = N3.frac (1455356459177956996002896231992988994271631359120799) (10060498237934240988973883671408406789819268390299973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F01LogH4 = N3.frac (42461100978231035076377780) (377205765286096839770397819) := rfl
  have hInt19 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377205765286096839770397819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1437214033990605855567697667344058112831324055757139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61038808863981184160521 : Int) * (42461100978231035076377780 : Int) * (1437214033990605855567697667344058112831324055757139 : Int) = (2591775026764448633599794949847268777186757623380 : Int) * 3810159245314109492630281 * 377205765286096839770397819 := rfl
  have hBridge23 : ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH4) = N3.frac (2591775026764448633599794949847268777186757623380) (1437214033990605855567697667344058112831324055757139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1437214033990605855567697667344058112831324055757139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10060498237934240988973883671408406789819268390299973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1437214033990605855567697667344058112831324055757139 + (2591775026764448633599794949847268777186757623380 : Int) * 7) * (10060498237934240988973883671408406789819268390299973 : Int) = (1455356459177956996002896231992988994271631359120799 : Int) * 7 * 1437214033990605855567697667344058112831324055757139 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH4)) = N3.frac (1455356459177956996002896231992988994271631359120799) (10060498237934240988973883671408406789819268390299973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10060498237934240988973883671408406789819268390299973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10060498237934240988973883671408406789819268390299973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1455356459177956996002896231992988994271631359120799 : Int) * 10060498237934240988973883671408406789819268390299973 = (1455356459177956996002896231992988994271631359120799 : Int) * 10060498237934240988973883671408406789819268390299973 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH4)) = q11EdgeS004G029082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 3 2 q11EdgeS004G029082F01LogH4 q11EdgeS004G029082F01LogH3 q11EdgeS004G029082F01LogH4_exact hBridge32
theorem q11EdgeS004G029082F01LogH2_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 2 4 = q11EdgeS004G029082F01LogH2 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH2 = N3.frac (38776266497435074762759705274726448354361702409024520477892173829167602163808) (191660501868657280016610731952634394235076476460080768274916227734751866412065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F01LogH3 = N3.frac (1455356459177956996002896231992988994271631359120799) (10060498237934240988973883671408406789819268390299973) := rfl
  have hInt19 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10060498237934240988973883671408406789819268390299973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38332100373731456003322146390526878847015295292016153654983245546950373282413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61038808863981184160521 : Int) * (1455356459177956996002896231992988994271631359120799 : Int) * (38332100373731456003322146390526878847015295292016153654983245546950373282413 : Int) = (88833224740723751887511776839913901469281423401673364581785656443445776279 : Int) * 3810159245314109492630281 * 10060498237934240988973883671408406789819268390299973 := rfl
  have hBridge23 : ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH3) = N3.frac (88833224740723751887511776839913901469281423401673364581785656443445776279) (38332100373731456003322146390526878847015295292016153654983245546950373282413) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38332100373731456003322146390526878847015295292016153654983245546950373282413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (191660501868657280016610731952634394235076476460080768274916227734751866412065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38332100373731456003322146390526878847015295292016153654983245546950373282413 + (88833224740723751887511776839913901469281423401673364581785656443445776279 : Int) * 5) * (191660501868657280016610731952634394235076476460080768274916227734751866412065 : Int) = (38776266497435074762759705274726448354361702409024520477892173829167602163808 : Int) * 5 * 38332100373731456003322146390526878847015295292016153654983245546950373282413 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH3)) = N3.frac (38776266497435074762759705274726448354361702409024520477892173829167602163808) (191660501868657280016610731952634394235076476460080768274916227734751866412065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (191660501868657280016610731952634394235076476460080768274916227734751866412065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (191660501868657280016610731952634394235076476460080768274916227734751866412065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38776266497435074762759705274726448354361702409024520477892173829167602163808 : Int) * 191660501868657280016610731952634394235076476460080768274916227734751866412065 = (38776266497435074762759705274726448354361702409024520477892173829167602163808 : Int) * 191660501868657280016610731952634394235076476460080768274916227734751866412065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH3)) = q11EdgeS004G029082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 2 3 q11EdgeS004G029082F01LogH3 q11EdgeS004G029082F01LogH2 q11EdgeS004G029082F01LogH3_exact hBridge32
theorem q11EdgeS004G029082F01LogH1_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 1 5 = q11EdgeS004G029082F01LogH1 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH1 = N3.frac (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723) (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F01LogH2 = N3.frac (38776266497435074762759705274726448354361702409024520477892173829167602163808) (191660501868657280016610731952634394235076476460080768274916227734751866412065) := rfl
  have hInt19 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (191660501868657280016610731952634394235076476460080768274916227734751866412065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61038808863981184160521 : Int) * (38776266497435074762759705274726448354361702409024520477892173829167602163808 : Int) * (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) = (2366857119195736666687629131493039840365952691618224600637280962981737289186829348023610455608623968 : Int) * 3810159245314109492630281 * 191660501868657280016610731952634394235076476460080768274916227734751866412065 := rfl
  have hBridge23 : ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH2) = N3.frac (2366857119195736666687629131493039840365952691618224600637280962981737289186829348023610455608623968) (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 + (2366857119195736666687629131493039840365952691618224600637280962981737289186829348023610455608623968 : Int) * 3) * (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) = (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723 : Int) * 3 * 730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH2)) = N3.frac (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723) (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723 : Int) * 730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 = (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723 : Int) * 730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH2)) = q11EdgeS004G029082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 1 4 q11EdgeS004G029082F01LogH2 q11EdgeS004G029082F01LogH1 q11EdgeS004G029082F01LogH2_exact hBridge32
theorem q11EdgeS004G029082F01LogH0_exact : hsum (q11EdgeS004G029082F01LogY ^ 2) 0 6 = q11EdgeS004G029082F01LogH0 := by
  have hBridge1 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt2 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge6 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge8 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F01LogH0 = N3.frac (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148) (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F01LogH1 = N3.frac (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723) (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265) := rfl
  have hInt19 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (61038808863981184160521 : Int) * (245785868171331301397044994345474828834129594840667415242063591551525087601298873924209524100622870723 : Int) * (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) = (15002476628777567842952887159224583893471007382235880909980034552980484523329194486992311311102659524190738186892559863326683 : Int) * 3810159245314109492630281 * 730257033156406694191072095641945366981290926447147571924278931765630050936336133728557740935042740265 := rfl
  have hBridge23 : ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH1) = N3.frac (15002476628777567842952887159224583893471007382235880909980034552980484523329194486992311311102659524190738186892559863326683) (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 + (15002476628777567842952887159224583893471007382235880909980034552980484523329194486992311311102659524190738186892559863326683 : Int) * 1) * (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) = (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148 : Int) * 1 * 2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH1)) = N3.frac (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148) (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148 : Int) * 2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 = (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148 : Int) * 2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F01LogY ^ 2) * q11EdgeS004G029082F01LogH1)) = q11EdgeS004G029082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 0 5 q11EdgeS004G029082F01LogH1 q11EdgeS004G029082F01LogH0 q11EdgeS004G029082F01LogH1_exact hBridge32
theorem q11EdgeS004G029082F01LogP0_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F01LogP0 := by
  have hBridge1 : q11EdgeS004G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082F01LogP1_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F01LogP1 := by
  have hBridge1 : q11EdgeS004G029082F01LogP1 = N3.frac (61038808863981184160521) (3810159245314109492630281) := rfl
  have hBridge2 : q11EdgeS004G029082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt4 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge8 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge10 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (61038808863981184160521 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1 * 3810159245314109492630281 := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogP0 * (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61038808863981184160521 : Int) * 3810159245314109492630281 = (61038808863981184160521 : Int) * 3810159245314109492630281 := rfl
  have hBridge19 : (q11EdgeS004G029082F01LogP0 * (q11EdgeS004G029082F01LogY ^ 2)) = q11EdgeS004G029082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 0 q11EdgeS004G029082F01LogP0 q11EdgeS004G029082F01LogP1 q11EdgeS004G029082F01LogP0_exact hBridge19
theorem q11EdgeS004G029082F01LogP2_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F01LogP2 := by
  have hBridge1 : q11EdgeS004G029082F01LogP2 = N3.frac (3725736187533627977636851581352103299494991441) (14517313474652584399673713811556142553851758138961) := rfl
  have hBridge2 : q11EdgeS004G029082F01LogP1 = N3.frac (61038808863981184160521) (3810159245314109492630281) := rfl
  have hBridge3 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt4 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge8 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge10 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge9.trans hBridge8
  have hInt11 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14517313474652584399673713811556142553851758138961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (61038808863981184160521 : Int) * (61038808863981184160521 : Int) * (14517313474652584399673713811556142553851758138961 : Int) = (3725736187533627977636851581352103299494991441 : Int) * 3810159245314109492630281 * 3810159245314109492630281 := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogP1 * (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (3725736187533627977636851581352103299494991441) (14517313474652584399673713811556142553851758138961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14517313474652584399673713811556142553851758138961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (14517313474652584399673713811556142553851758138961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3725736187533627977636851581352103299494991441 : Int) * 14517313474652584399673713811556142553851758138961 = (3725736187533627977636851581352103299494991441 : Int) * 14517313474652584399673713811556142553851758138961 := rfl
  have hBridge19 : (q11EdgeS004G029082F01LogP1 * (q11EdgeS004G029082F01LogY ^ 2)) = q11EdgeS004G029082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 1 q11EdgeS004G029082F01LogP1 q11EdgeS004G029082F01LogP2 q11EdgeS004G029082F01LogP1_exact hBridge19
theorem q11EdgeS004G029082F01LogP3_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F01LogP3 := by
  have hBridge1 : q11EdgeS004G029082F01LogP3 = N3.frac (227414499028483074845412915891945461581148861807052609003281665100761) (55313276152570643583437440678970965147208218314597624321765145089394478041) := rfl
  have hBridge2 : q11EdgeS004G029082F01LogP2 = N3.frac (3725736187533627977636851581352103299494991441) (14517313474652584399673713811556142553851758138961) := rfl
  have hBridge3 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt4 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge8 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge10 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge9.trans hBridge8
  have hInt11 : (14517313474652584399673713811556142553851758138961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55313276152570643583437440678970965147208218314597624321765145089394478041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3725736187533627977636851581352103299494991441 : Int) * (61038808863981184160521 : Int) * (55313276152570643583437440678970965147208218314597624321765145089394478041 : Int) = (227414499028483074845412915891945461581148861807052609003281665100761 : Int) * 14517313474652584399673713811556142553851758138961 * 3810159245314109492630281 := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogP2 * (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (227414499028483074845412915891945461581148861807052609003281665100761) (55313276152570643583437440678970965147208218314597624321765145089394478041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55313276152570643583437440678970965147208218314597624321765145089394478041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55313276152570643583437440678970965147208218314597624321765145089394478041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (227414499028483074845412915891945461581148861807052609003281665100761 : Int) * 55313276152570643583437440678970965147208218314597624321765145089394478041 = (227414499028483074845412915891945461581148861807052609003281665100761 : Int) * 55313276152570643583437440678970965147208218314597624321765145089394478041 := rfl
  have hBridge19 : (q11EdgeS004G029082F01LogP2 * (q11EdgeS004G029082F01LogY ^ 2)) = q11EdgeS004G029082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 2 q11EdgeS004G029082F01LogP2 q11EdgeS004G029082F01LogP3 q11EdgeS004G029082F01LogP2_exact hBridge19
theorem q11EdgeS004G029082F01LogP4_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F01LogP4 := by
  have hBridge1 : q11EdgeS004G029082F01LogP4 = N3.frac (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481) (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521) := rfl
  have hBridge2 : q11EdgeS004G029082F01LogP3 = N3.frac (227414499028483074845412915891945461581148861807052609003281665100761) (55313276152570643583437440678970965147208218314597624321765145089394478041) := rfl
  have hBridge3 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt4 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge8 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge10 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge9.trans hBridge8
  have hInt11 : (55313276152570643583437440678970965147208218314597624321765145089394478041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (227414499028483074845412915891945461581148861807052609003281665100761 : Int) * (61038808863981184160521 : Int) * (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 : Int) = (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481 : Int) * 55313276152570643583437440678970965147208218314597624321765145089394478041 * 3810159245314109492630281 := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogP3 * (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481) (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481 : Int) * 210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 = (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481 : Int) * 210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 := rfl
  have hBridge19 : (q11EdgeS004G029082F01LogP3 * (q11EdgeS004G029082F01LogY ^ 2)) = q11EdgeS004G029082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 3 q11EdgeS004G029082F01LogP3 q11EdgeS004G029082F01LogP4 q11EdgeS004G029082F01LogP3_exact hBridge19
theorem q11EdgeS004G029082F01LogP5_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F01LogP5 := by
  have hBridge1 : q11EdgeS004G029082F01LogP5 = N3.frac (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601) (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401) := rfl
  have hBridge2 : q11EdgeS004G029082F01LogP4 = N3.frac (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481) (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521) := rfl
  have hBridge3 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt4 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge8 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge10 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge9.trans hBridge8
  have hInt11 : (210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (13881110139097613102639248181300207474399104427457700389627670049079896081950744244663256481 : Int) * (61038808863981184160521 : Int) * (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 : Int) = (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601 : Int) * 210752390521329493273036679838945271856072417445064234321581221288782121482348090542152306186159521 * 3810159245314109492630281 := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogP4 * (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601) (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601 : Int) * 803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 = (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601 : Int) * 803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 := rfl
  have hBridge19 : (q11EdgeS004G029082F01LogP4 * (q11EdgeS004G029082F01LogY ^ 2)) = q11EdgeS004G029082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 4 q11EdgeS004G029082F01LogP4 q11EdgeS004G029082F01LogP5 q11EdgeS004G029082F01LogP4_exact hBridge19
theorem q11EdgeS004G029082F01LogP6_exact : (q11EdgeS004G029082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F01LogP6 := by
  have hBridge1 : q11EdgeS004G029082F01LogP6 = N3.frac (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121) (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681) := rfl
  have hBridge2 : q11EdgeS004G029082F01LogP5 = N3.frac (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601) (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401) := rfl
  have hBridge3 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hInt4 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge8 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge10 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge9.trans hBridge8
  have hInt11 : (803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (847286428600250474870451503632991675788366521007019037976573277960851566014953694836224578154676080647644097586601 : Int) * (61038808863981184160521 : Int) * (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 : Int) = (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121 : Int) * 803000169216893264942699664659247481762653203481893841068817237201657387684881152699896201610647692320682967267592141055401 * 3810159245314109492630281 := rfl
  have hBridge15 : (q11EdgeS004G029082F01LogP5 * (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121) (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121 : Int) * 3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 = (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121 : Int) * 3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 := rfl
  have hBridge19 : (q11EdgeS004G029082F01LogP5 * (q11EdgeS004G029082F01LogY ^ 2)) = q11EdgeS004G029082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01LogY ^ 2) 5 q11EdgeS004G029082F01LogP5 q11EdgeS004G029082F01LogP6 q11EdgeS004G029082F01LogP5_exact hBridge19
def q11EdgeS004G029082F01LogPositive : QI := ⟨((2768661989409 : Rat) / 1099511627776), ((2768661989421 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082F01LogPositive_exact : logPos q11EdgeS004G029082F01LogArgument q11EdgeS004G029082F01LogK = q11EdgeS004G029082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082F01LogArgument q11EdgeS004G029082F01LogK q11EdgeS004G029082F01LogDown q11EdgeS004G029082F01LogUp q11EdgeS004G029082F01LogY q11EdgeS004G029082F01LogH0 q11EdgeS004G029082F01LogP6 q11EdgeS004G029082F01LogPositive
    q11EdgeS004G029082F01LogDown_exact q11EdgeS004G029082F01LogUp_exact q11EdgeS004G029082F01LogY_exact q11EdgeS004G029082F01LogH0_exact q11EdgeS004G029082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F01LogDown = N3.frac (852451293315) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082F01LogUp = N3.frac (213112823329) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G029082F01LogY = N3.frac (-247060334461) (1951962921091) := rfl
  have hBridge7 : q11EdgeS004G029082F01LogH0 = N3.frac (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148) (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465) := rfl
  have hBridge8 : q11EdgeS004G029082F01LogP6 = N3.frac (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121) (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (852451293315 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 852451293314 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1951962921091 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1951962921090 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-247060334461 : Int) * 1 < (0 : Int) * 1951962921091 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 247060334460 rfl
  have hBridge16 : q11EdgeS004G029082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082F01LogY) = N3.frac (247060334461) (1951962921091) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-247060334461) (1951962921091))
  have hInt18 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-247060334461 : Int) * (2797398062965312730869407225203517108201064357446998040213431761456723332851442388592132649891996913415357219769099328620291148 : Int) * (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) = (-691126101056763700730057028371590885545690486187041391895541978810098435191419985351845023395594972955577812529944761321659680696077651228 : Int) * 1951962921091 * 2782395586336535163026454338044292524307593350064762159303451726903742848328113194105140338580894253891166481582206768756964465 := rfl
  have hBridge22 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0) = N3.frac (-691126101056763700730057028371590885545690486187041391895541978810098435191419985351845023395594972955577812529944761321659680696077651228) (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-691126101056763700730057028371590885545690486187041391895541978810098435191419985351845023395594972955577812529944761321659680696077651228 : Int) * (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) = (-1382252202113527401460114056743181771091380972374082783791083957620196870382839970703690046791189945911155625059889522643319361392155302456 : Int) * 1 * 5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) = N3.frac (-1382252202113527401460114056743181771091380972374082783791083957620196870382839970703690046791189945911155625059889522643319361392155302456) (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5972144783470118401722970946623480852281215166348442236082813389912749231138814268996793746204476570461524214082545895436620978544337106103388157589610825189971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (247060334461 : Int) * (51717354368375929392709446984041224564136548033823898746226327871491498204901244513406612668926646761627244529319595196731552704282779121 : Int) * (5972144783470118401722970946623480852281215166348442236082813389912749231138814268996793746204476570461524214082545895436620978544337106103388157589610825189971 : Int) = (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * 1951962921091 * 3059558518730540259334409653483397072076978265915245433027631806899079276471050371370209118029546597479059118721831251236628554114734594222831197681 := rfl
  have hBridge32 : ((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) = N3.frac (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781) (5972144783470118401722970946623480852281215166348442236082813389912749231138814268996793746204476570461524214082545895436620978544337106103388157589610825189971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1951962921091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-247060334461 : Int) * (-247060334461 : Int) * (3810159245314109492630281 : Int) = (61038808863981184160521 : Int) * 1951962921091 * 1951962921091 := rfl
  have hBridge37 : (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) = N3.frac (61038808863981184160521) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082F01LogY ^ 2) = (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogY) := pow_two q11EdgeS004G029082F01LogY
  have hBridge39 : (q11EdgeS004G029082F01LogY ^ 2) = N3.frac (61038808863981184160521) (3810159245314109492630281) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3810159245314109492630281 - (61038808863981184160521 : Int) * 1) * (3810159245314109492630281 : Int) = (3749120436450128308469760 : Int) * 1 * 3810159245314109492630281 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2)) = N3.frac (3749120436450128308469760) (3810159245314109492630281) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (5972144783470118401722970946623480852281215166348442236082813389912749231138814268996793746204476570461524214082545895436620978544337106103388157589610825189971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3810159245314109492630281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5876470933513696753946716588209243425390662499744616558016518010241057075476741760765109544481541269110443265320142401610995181817552958343647354632536231772160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3749120436450128308469760 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * 3810159245314109492630281 * (5876470933513696753946716588209243425390662499744616558016518010241057075476741760765109544481541269110443265320142401610995181817552958343647354632536231772160 : Int) = (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * 5972144783470118401722970946623480852281215166348442236082813389912749231138814268996793746204476570461524214082545895436620978544337106103388157589610825189971 * (3749120436450128308469760 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))) = N3.frac (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781) (5876470933513696753946716588209243425390662499744616558016518010241057075476741760765109544481541269110443265320142401610995181817552958343647354632536231772160) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (5876470933513696753946716588209243425390662499744616558016518010241057075476741760765109544481541269110443265320142401610995181817552958343647354632536231772160 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * (2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 : Int) = (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * 1 * 5876470933513696753946716588209243425390662499744616558016518010241057075476741760765109544481541269110443265320142401610995181817552958343647354632536231772160 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2)))) = N3.frac (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781) (2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS004G029082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS004G029082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G029082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((213112823329 : Int) * 1099511627776 - (852451293315 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G029082F01LogUp - q11EdgeS004G029082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (852451293315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (852451293315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (852451293315 : Int) = (1 : Int) * 1099511627776 * (852451293315 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082F01LogUp - q11EdgeS004G029082F01LogDown) / q11EdgeS004G029082F01LogDown) = N3.frac (1) (852451293315) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1382252202113527401460114056743181771091380972374082783791083957620196870382839970703690046791189945911155625059889522643319361392155302456 : Int) * 2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 - (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * 5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315) * (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) = (-172740999312018851835637921369542212785570600201579535377937336868582335918624177820554637379516185389205942799982617700548378911435079333609023839268378437332763 : Int) * 5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 * 2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) = N3.frac (-172740999312018851835637921369542212785570600201579535377937336868582335918624177820554637379516185389205942799982617700548378911435079333609023839268378437332763) (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-172740999312018851835637921369542212785570600201579535377937336868582335918624177820554637379516185389205942799982617700548378911435079333609023839268378437332763 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480) * (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 : Int) = (162992933124717802250522836327593536355966375916845897119754007702551410110674960793229504297225874467298449326697361297212705259680583938736180349184965936850059074067451013589 : Int) * 678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogK : Rat) * L2.lo)) = N3.frac (162992933124717802250522836327593536355966375916845897119754007702551410110674960793229504297225874467298449326697361297212705259680583938736180349184965936850059074067451013589) (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1382252202113527401460114056743181771091380972374082783791083957620196870382839970703690046791189945911155625059889522643319361392155302456 : Int) * 2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 + (12777306867689016517144516586871572670227584502910524365017675125534535773420882578957378924474097210802829574023531710065626505151952436756847588781 : Int) * 5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315) * (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) = (-172740999306115736062765595738621446122435933627934391337592674611944170010627222293234189628037876326098909888591710437349507261384759888228821813486714851315941 : Int) * 5431133016336168864196953709797466007887944037784579678500126314726138283203644395981968017074859113428378318590593175792796712151486031315 * 2938235466756848376973358294104621712695331249872308279008259005120528537738370880382554772240770634555221632660071200805497590908776479171823677316268115886080 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) = N3.frac (-172740999306115736062765595738621446122435933627934391337592674611944170010627222293234189628037876326098909888591710437349507261384759888228821813486714851315941) (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (852451293315 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-172740999306115736062765595738621446122435933627934391337592674611944170010627222293234189628037876326098909888591710437349507261384759888228821813486714851315941 : Int) * 852451293315 + (1 : Int) * 678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480) * (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) = (-172740999305319523542304294694955205901033275791986004430287272311792217392690402508778228410714997130312516647811509842007442058073115190592402970101583950008549 : Int) * 678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 * 852451293315 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogUp - q11EdgeS004G029082F01LogDown) / q11EdgeS004G029082F01LogDown)) = N3.frac (-172740999305319523542304294694955205901033275791986004430287272311792217392690402508778228410714997130312516647811509842007442058073115190592402970101583950008549) (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-172740999305319523542304294694955205901033275791986004430287272311792217392690402508778228410714997130312516647811509842007442058073115190592402970101583950008549 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480) * (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 : Int) = (162992933125356699983834351777677300888519162502972816046963914340856323762688492156955908233389914360674504735339327156136613649910750367546385870116830098730454875405668914731 : Int) * 678732392820831975080845765938167615632621518720503212450907830182842092217563673368370152387618016582256197144476447386069943499927366688691269460057934769684480 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogUp - q11EdgeS004G029082F01LogDown) / q11EdgeS004G029082F01LogDown)) + ((q11EdgeS004G029082F01LogK : Rat) * L2.hi)) = N3.frac (162992933125356699983834351777677300888519162502972816046963914340856323762688492156955908233389914360674504735339327156136613649910750367546385870116830098730454875405668914731) (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2768661989409 : Int) * 64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 ≤ (162992933124717802250522836327593536355966375916845897119754007702551410110674960793229504297225874467298449326697361297212705259680583938736180349184965936850059074067451013589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 64167194144522858605005533591577701929540046846994027491258139243932082319222037584405199397501713242413922732620393600181273966748531288554872906113921737662413170382485848064 rfl
  have hInt115 : (162992933124717802250522836327593536355966375916845897119754007702551410110674960793229504297225874467298449326697361297212705259680583938736180349184965936850059074067451013589 : Int) * 1099511627776 < ((2768661989409 : Int)+1) * 64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 561770930095669291956228449339467224877135953346931337754524614752657005115318350536106944396062081669042845885737322715105837855747913781559499363405110337586829617514151935 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogK : Rat) * L2.lo))) = N3.frac (2768661989409) 1099511627776 := root129_rdn_cert (2768661989409 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2768661989421 : Int)-1) * 64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 < (162992933125356699983834351777677300888519162502972816046963914340856323762688492156955908233389914360674504735339327156136613649910750367546385870116830098730454875405668914731 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54624065059460143145399367878498961188097685031391586287742519742922639460358635262667926158734347135398040499097443314195201556599355343750121461095282962202296774005155168255 rfl
  have hInt119 : (162992933125356699983834351777677300888519162502972816046963914340856323762688492156955908233389914360674504735339327156136613649910750367546385870116830098730454875405668914731 : Int) * 1099511627776 ≤ (2768661989421 : Int) * 64728965074618527896961762040917169154417182800340958829012663858684739324337355934941306341897775324082965578506130922896379804604279202336432405477326848000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10104900015158384751562394162418207966319497768949372541270144115762099863978720672273380183163428188684925079408687608701178248004923858586310944382043885797703225994844831744 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogUp - q11EdgeS004G029082F01LogDown) / q11EdgeS004G029082F01LogDown)) + ((q11EdgeS004G029082F01LogK : Rat) * L2.hi))) = N3.frac (2768661989421) 1099511627776 := root129_rup_cert (2768661989421 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082F01LogPositive.lo = N3.frac (2768661989409) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G029082F01LogPositive.hi = N3.frac (2768661989421) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2768661989409 : Int) * 1099511627776 = (2768661989409 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogK : Rat) * L2.lo))) = q11EdgeS004G029082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2768661989421 : Int) * 1099511627776 = (2768661989421 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082F01LogY * q11EdgeS004G029082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F01LogY) * q11EdgeS004G029082F01LogP6) / ((1 : Rat) - (q11EdgeS004G029082F01LogY ^ 2))))) + ((q11EdgeS004G029082F01LogUp - q11EdgeS004G029082F01LogDown) / q11EdgeS004G029082F01LogDown)) + ((q11EdgeS004G029082F01LogK : Rat) * L2.hi))) = q11EdgeS004G029082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082F01LogValue : QI := ⟨((2768661989409 : Rat) / 1099511627776), ((2768661989421 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082F01LogValue_exact : logI q11EdgeS004G029082F01LogArgument = q11EdgeS004G029082F01LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082F01LogArgument q11EdgeS004G029082F01LogK q11EdgeS004G029082F01LogPositive q11EdgeS004G029082F01LogValue q11EdgeS004G029082F01LogK_exact q11EdgeS004G029082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F01LogArgument = N3.frac (1879849891230677399464824480401774366085241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (1879849891230677399464824480401774366085241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1879849891230677399464824480401774366085240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F01LogPositive.lo = N3.frac (2768661989409) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082F01LogPositive.hi = N3.frac (2768661989421) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082F01LogValue.lo = N3.frac (2768661989409) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082F01LogValue.hi = N3.frac (2768661989421) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2768661989409 : Int) * 1099511627776 = (2768661989409 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082F01LogPositive.lo = q11EdgeS004G029082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2768661989421 : Int) * 1099511627776 = (2768661989421 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082F01LogPositive.hi = q11EdgeS004G029082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082F01AtanMagnitude : Rat := ((1324393244825337874421 : Rat) / 354728662912500000000)
def q11EdgeS004G029082F01AtanReduced : Rat := ((354728662912500000000 : Rat) / 1324393244825337874421)
def q11EdgeS004G029082F01AtanRatio : Rat := ((94521406824662125579 : Rat) / 5652301642213851497684)
def q11EdgeS004G029082F01AtanDown : Rat := ((9193368689 : Rat) / 549755813888)
def q11EdgeS004G029082F01AtanUp : Rat := ((18386737379 : Rat) / 1099511627776)
def q11EdgeS004G029082F01AtanIndex : Nat := 1
theorem q11EdgeS004G029082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082F01AtanArgument = q11EdgeS004G029082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082F01AtanArgument = N3.frac (1324393244825337874421) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (1324393244825337874421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324393244825337874421 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082F01AtanMagnitude = N3.frac (1324393244825337874421) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1324393244825337874421 : Int) * 354728662912500000000 = (1324393244825337874421 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082F01AtanArgument = q11EdgeS004G029082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082F01AtanMagnitude = q11EdgeS004G029082F01AtanReduced := by
  have hBridge1 : q11EdgeS004G029082F01AtanMagnitude = N3.frac (1324393244825337874421) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (1 : Int) * 354728662912500000000 < (1324393244825337874421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969664581912837874420 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 354728662912500000000 * (1324393244825337874421 : Int) = (354728662912500000000 : Int) * 1 * (1324393244825337874421 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082F01AtanMagnitude) = N3.frac (354728662912500000000) (1324393244825337874421) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082F01AtanReduced = N3.frac (354728662912500000000) (1324393244825337874421) := rfl
  have hInt14 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (354728662912500000000 : Int) * 1324393244825337874421 = (354728662912500000000 : Int) * 1324393244825337874421 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082F01AtanMagnitude) = q11EdgeS004G029082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082F01AtanIndex_exact : atIdx q11EdgeS004G029082F01AtanReduced = q11EdgeS004G029082F01AtanIndex := by
  have hBridge1 : q11EdgeS004G029082F01AtanReduced = N3.frac (354728662912500000000) (1324393244825337874421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (1324393244825337874421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324393244825337874420 rfl
  have hInt12 : (1 : Int) * 1324393244825337874421 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1513436058474662125579 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1324393244825337874421 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1324393244825337874420 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (354728662912500000000 : Int) * 8 < (3 : Int) * 1324393244825337874421 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1135350431176013623262 rfl
  have hBridge25 : q11EdgeS004G029082F01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G029082F01AtanIndex]
theorem q11EdgeS004G029082F01AtanRatio_exact : (q11EdgeS004G029082F01AtanReduced - (q11EdgeS004G029082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082F01AtanReduced * ((q11EdgeS004G029082F01AtanIndex : Rat) / 4)) = q11EdgeS004G029082F01AtanRatio := by
  have hBridge1 : q11EdgeS004G029082F01AtanReduced = N3.frac (354728662912500000000) (1324393244825337874421) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G029082F01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082F01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G029082F01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5297572979301351497684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((354728662912500000000 : Int) * 4 - (1 : Int) * 1324393244825337874421) * (5297572979301351497684 : Int) = (94521406824662125579 : Int) * 1324393244825337874421 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082F01AtanReduced - ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (94521406824662125579) (5297572979301351497684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354728662912500000000 : Int) * (1 : Int) * (1324393244825337874421 : Int) = (88682165728125000000 : Int) * 1324393244825337874421 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082F01AtanReduced * ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (88682165728125000000) (1324393244825337874421) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1324393244825337874421 + (88682165728125000000 : Int) * 1) * (1324393244825337874421 : Int) = (1413075410553462874421 : Int) * 1 * 1324393244825337874421 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082F01AtanReduced * ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1413075410553462874421) (1324393244825337874421) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (5297572979301351497684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1324393244825337874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5652301642213851497684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1413075410553462874421 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (94521406824662125579 : Int) * 1324393244825337874421 * (5652301642213851497684 : Int) = (94521406824662125579 : Int) * 5297572979301351497684 * (1413075410553462874421 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082F01AtanReduced - ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F01AtanReduced * ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (94521406824662125579) (5652301642213851497684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082F01AtanRatio = N3.frac (94521406824662125579) (5652301642213851497684) := rfl
  have hInt35 : (5652301642213851497684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (5652301642213851497684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (94521406824662125579 : Int) * 5652301642213851497684 = (94521406824662125579 : Int) * 5652301642213851497684 := rfl
  have hBridge38 : ((q11EdgeS004G029082F01AtanReduced - ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F01AtanReduced * ((q11EdgeS004G029082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082F01AtanDown_exact : rdn q11EdgeS004G029082F01AtanRatio = q11EdgeS004G029082F01AtanDown := by
  have hBridge1 : q11EdgeS004G029082F01AtanRatio = N3.frac (94521406824662125579) (5652301642213851497684) := rfl
  have hInt2 : 0 < (5652301642213851497684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18386737378 : Int) * 5652301642213851497684 ≤ (94521406824662125579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 837563114774733249752 rfl
  have hInt4 : (94521406824662125579 : Int) * 1099511627776 < ((18386737378 : Int)+1) * 5652301642213851497684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4814738527439118247931 rfl
  have hBridge5 : (rdn q11EdgeS004G029082F01AtanRatio) = N3.frac (18386737378) 1099511627776 := root129_rdn_cert (18386737378 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18386737378 : Int) * 549755813888 = (9193368689 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082F01AtanRatio) = q11EdgeS004G029082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082F01AtanUp_exact : rup q11EdgeS004G029082F01AtanRatio = q11EdgeS004G029082F01AtanUp := by
  have hBridge1 : q11EdgeS004G029082F01AtanRatio = N3.frac (94521406824662125579) (5652301642213851497684) := rfl
  have hInt2 : 0 < (5652301642213851497684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18386737379 : Int)-1) * 5652301642213851497684 < (94521406824662125579 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 837563114774733249751 rfl
  have hInt4 : (94521406824662125579 : Int) * 1099511627776 ≤ (18386737379 : Int) * 5652301642213851497684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4814738527439118247932 rfl
  have hBridge5 : (rup q11EdgeS004G029082F01AtanRatio) = N3.frac (18386737379) 1099511627776 := root129_rup_cert (18386737379 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F01AtanUp = N3.frac (18386737379) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18386737379 : Int) * 1099511627776 = (18386737379 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082F01AtanRatio) = q11EdgeS004G029082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082F01AtanH0 : Rat := ((8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS004G029082F01AtanH1 : Rat := ((9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS004G029082F01AtanH2 : Rat := ((19127820204184432431745999555946853699260582899203392475472817234146150117 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS004G029082F01AtanH3 : Rat := ((9041074942510383553657126412253912376225438390399 : Rat) / (693 * 2 ^ 156))
def q11EdgeS004G029082F01AtanH4 : Rat := ((3323785341689563260233495 : Rat) / (99 * 2 ^ 78))
def q11EdgeS004G029082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F01AtanP1 : Rat := ((84518027851885578721 : Rat) / (1 * 2 ^ 78))
def q11EdgeS004G029082F01AtanP2 : Rat := ((7143297031972106412213246166813087995841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS004G029082F01AtanP3 : Rat := ((603737377502510079051871780182031268463467897281108326099361 : Rat) / (1 * 2 ^ 234))
def q11EdgeS004G029082F01AtanP4 : Rat := ((51026692486981504658302877841202234101497834116357006217112546480192734033297281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS004G029082F01AtanP5 : Rat := ((4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601 : Rat) / (1 * 2 ^ 390))
def q11EdgeS004G029082F01AtanP6 : Rat := ((364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS004G029082F01AtanH6_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 6 0 = q11EdgeS004G029082F01AtanH6 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082F01AtanH5_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 5 1 = q11EdgeS004G029082F01AtanH5 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-84518027851885578721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH6)) = q11EdgeS004G029082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F01AtanDown ^ 2) 5 0 q11EdgeS004G029082F01AtanH6 q11EdgeS004G029082F01AtanH5 q11EdgeS004G029082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c35933bd34614de1 : q11EdgeS004G029082F01AtanH4 = N3.frac (3323785341689563260233495) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanH4_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 4 2 = q11EdgeS004G029082F01AtanH4 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH4 = N3.frac (3323785341689563260233495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c35933bd34614de1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-84518027851885578721 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-84518027851885578721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH5) = N3.frac (-84518027851885578721) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-84518027851885578721 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323785341689563260233495 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH5)) = N3.frac (3323785341689563260233495) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323785341689563260233495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323785341689563260233495 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH5)) = q11EdgeS004G029082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F01AtanDown ^ 2) 4 1 q11EdgeS004G029082F01AtanH5 q11EdgeS004G029082F01AtanH4 q11EdgeS004G029082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6478f2b91413f88a : q11EdgeS004G029082F01AtanH3 = N3.frac (9041074942510383553657126412253912376225438390399) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanH3_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 3 3 = q11EdgeS004G029082F01AtanH3 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH3 = N3.frac (9041074942510383553657126412253912376225438390399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6478f2b91413f88a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F01AtanH4 = N3.frac (3323785341689563260233495) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_c35933bd34614de1
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-84518027851885578721 : Int) * (3323785341689563260233495 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-280919782082607532596212882584115413663459895 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH4) = N3.frac (-280919782082607532596212882584115413663459895) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-280919782082607532596212882584115413663459895 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041074942510383553657126412253912376225438390399 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH4)) = N3.frac (9041074942510383553657126412253912376225438390399) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041074942510383553657126412253912376225438390399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041074942510383553657126412253912376225438390399 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH4)) = q11EdgeS004G029082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F01AtanDown ^ 2) 3 2 q11EdgeS004G029082F01AtanH4 q11EdgeS004G029082F01AtanH3 q11EdgeS004G029082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_67a6d7f995aeea3c : q11EdgeS004G029082F01AtanH2 = N3.frac (19127820204184432431745999555946853699260582899203392475472817234146150117) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanH2_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 2 4 = q11EdgeS004G029082F01AtanH2 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH2 = N3.frac (19127820204184432431745999555946853699260582899203392475472817234146150117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67a6d7f995aeea3c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F01AtanH3 = N3.frac (9041074942510383553657126412253912376225438390399) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_6478f2b91413f88a
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-84518027851885578721 : Int) * (9041074942510383553657126412253912376225438390399 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-764133823802077404628738857012170986778234330583811087539982845099679 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH3) = N3.frac (-764133823802077404628738857012170986778234330583811087539982845099679) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-764133823802077404628738857012170986778234330583811087539982845099679 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127820204184432431745999555946853699260582899203392475472817234146150117 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH3)) = N3.frac (19127820204184432431745999555946853699260582899203392475472817234146150117) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127820204184432431745999555946853699260582899203392475472817234146150117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127820204184432431745999555946853699260582899203392475472817234146150117 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH3)) = q11EdgeS004G029082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F01AtanDown ^ 2) 2 3 q11EdgeS004G029082F01AtanH3 q11EdgeS004G029082F01AtanH2 q11EdgeS004G029082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_adb9049fc6aa477b : q11EdgeS004G029082F01AtanH1 = N3.frac (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanH1_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 1 5 = q11EdgeS004G029082F01AtanH1 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH1 = N3.frac (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_adb9049fc6aa477b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F01AtanH2 = N3.frac (19127820204184432431745999555946853699260582899203392475472817234146150117) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_67a6d7f995aeea3c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-84518027851885578721 : Int) * (19127820204184432431745999555946853699260582899203392475472817234146150117 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1616645640763119557558875655548366355713550306224331956605286413616287345149514813714686860357 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH2) = N3.frac (-1616645640763119557558875655548366355713550306224331956605286413616287345149514813714686860357) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1616645640763119557558875655548366355713550306224331956605286413616287345149514813714686860357 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH2)) = N3.frac (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH2)) = q11EdgeS004G029082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F01AtanDown ^ 2) 1 4 q11EdgeS004G029082F01AtanH2 q11EdgeS004G029082F01AtanH1 q11EdgeS004G029082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ecb3e9b8f12c6385 : q11EdgeS004G029082F01AtanH0 = N3.frac (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanH0_exact : hsum (-q11EdgeS004G029082F01AtanDown ^ 2) 0 6 = q11EdgeS004G029082F01AtanH0 := by
  have hBridge1 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge8 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (-84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F01AtanH0 = N3.frac (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecb3e9b8f12c6385
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F01AtanH1 = N3.frac (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_adb9049fc6aa477b
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-84518027851885578721 : Int) * (9635356114080530416248105462726610588199457243920080157452898842628039116079224841735196291310523 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-814361296412694269321196966641735510946627764262083768204721499213976892821098266255421797785949974755718789372181083 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH1) = N3.frac (-814361296412694269321196966641735510946627764262083768204721499213976892821098266255421797785949974755718789372181083) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-814361296412694269321196966641735510946627764262083768204721499213976892821098266255421797785949974755718789372181083 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH1)) = N3.frac (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F01AtanDown ^ 2)) * q11EdgeS004G029082F01AtanH1)) = q11EdgeS004G029082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F01AtanDown ^ 2) 0 5 q11EdgeS004G029082F01AtanH1 q11EdgeS004G029082F01AtanH0 q11EdgeS004G029082F01AtanH1_exact hBridge33
theorem q11EdgeS004G029082F01AtanP0_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F01AtanP0 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9777336e9aa9d790 : q11EdgeS004G029082F01AtanP1 = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanP1_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F01AtanP1 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP1 = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9777336e9aa9d790
  have hBridge2 : q11EdgeS004G029082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge10 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (84518027851885578721 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01AtanP0 * (q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (84518027851885578721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (84518027851885578721 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F01AtanP0 * (q11EdgeS004G029082F01AtanDown ^ 2)) = q11EdgeS004G029082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01AtanDown ^ 2) 0 q11EdgeS004G029082F01AtanP0 q11EdgeS004G029082F01AtanP1 q11EdgeS004G029082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7b362b9d6d4ce73b : q11EdgeS004G029082F01AtanP2 = N3.frac (7143297031972106412213246166813087995841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanP2_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F01AtanP2 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP2 = N3.frac (7143297031972106412213246166813087995841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b362b9d6d4ce73b
  have hBridge2 : q11EdgeS004G029082F01AtanP1 = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_9777336e9aa9d790
  have hBridge3 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge10 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (84518027851885578721 : Int) * (84518027851885578721 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7143297031972106412213246166813087995841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01AtanP1 * (q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (7143297031972106412213246166813087995841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7143297031972106412213246166813087995841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7143297031972106412213246166813087995841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F01AtanP1 * (q11EdgeS004G029082F01AtanDown ^ 2)) = q11EdgeS004G029082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01AtanDown ^ 2) 1 q11EdgeS004G029082F01AtanP1 q11EdgeS004G029082F01AtanP2 q11EdgeS004G029082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb1870fca3e7822d : q11EdgeS004G029082F01AtanP3 = N3.frac (603737377502510079051871780182031268463467897281108326099361) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanP3_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F01AtanP3 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP3 = N3.frac (603737377502510079051871780182031268463467897281108326099361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb1870fca3e7822d
  have hBridge2 : q11EdgeS004G029082F01AtanP2 = N3.frac (7143297031972106412213246166813087995841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_7b362b9d6d4ce73b
  have hBridge3 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge10 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7143297031972106412213246166813087995841 : Int) * (84518027851885578721 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (603737377502510079051871780182031268463467897281108326099361 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01AtanP2 * (q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (603737377502510079051871780182031268463467897281108326099361) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (603737377502510079051871780182031268463467897281108326099361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (603737377502510079051871780182031268463467897281108326099361 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F01AtanP2 * (q11EdgeS004G029082F01AtanDown ^ 2)) = q11EdgeS004G029082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01AtanDown ^ 2) 2 q11EdgeS004G029082F01AtanP2 q11EdgeS004G029082F01AtanP3 q11EdgeS004G029082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fc26e8336b1066f9 : q11EdgeS004G029082F01AtanP4 = N3.frac (51026692486981504658302877841202234101497834116357006217112546480192734033297281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanP4_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F01AtanP4 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP4 = N3.frac (51026692486981504658302877841202234101497834116357006217112546480192734033297281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc26e8336b1066f9
  have hBridge2 : q11EdgeS004G029082F01AtanP3 = N3.frac (603737377502510079051871780182031268463467897281108326099361) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cb1870fca3e7822d
  have hBridge3 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge10 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (603737377502510079051871780182031268463467897281108326099361 : Int) * (84518027851885578721 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (51026692486981504658302877841202234101497834116357006217112546480192734033297281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01AtanP3 * (q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (51026692486981504658302877841202234101497834116357006217112546480192734033297281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (51026692486981504658302877841202234101497834116357006217112546480192734033297281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (51026692486981504658302877841202234101497834116357006217112546480192734033297281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F01AtanP3 * (q11EdgeS004G029082F01AtanDown ^ 2)) = q11EdgeS004G029082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01AtanDown ^ 2) 3 q11EdgeS004G029082F01AtanP3 q11EdgeS004G029082F01AtanP4 q11EdgeS004G029082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7c90e3c7111da1a8 : q11EdgeS004G029082F01AtanP5 = N3.frac (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanP5_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F01AtanP5 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP5 = N3.frac (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c90e3c7111da1a8
  have hBridge2 : q11EdgeS004G029082F01AtanP4 = N3.frac (51026692486981504658302877841202234101497834116357006217112546480192734033297281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_fc26e8336b1066f9
  have hBridge3 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge10 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (51026692486981504658302877841202234101497834116357006217112546480192734033297281 : Int) * (84518027851885578721 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01AtanP4 * (q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F01AtanP4 * (q11EdgeS004G029082F01AtanDown ^ 2)) = q11EdgeS004G029082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01AtanDown ^ 2) 4 q11EdgeS004G029082F01AtanP4 q11EdgeS004G029082F01AtanP5 q11EdgeS004G029082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0f9fec3220dfb46d : q11EdgeS004G029082F01AtanP6 = N3.frac (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanP6_exact : (q11EdgeS004G029082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F01AtanP6 := by
  have hBridge1 : q11EdgeS004G029082F01AtanP6 = N3.frac (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0f9fec3220dfb46d
  have hBridge2 : q11EdgeS004G029082F01AtanP5 = N3.frac (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c90e3c7111da1a8
  have hBridge3 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9193368689 : Int) * (9193368689 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (84518027851885578721 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F01AtanDown ^ 2) = (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanDown) := pow_two q11EdgeS004G029082F01AtanDown
  have hBridge10 : (q11EdgeS004G029082F01AtanDown ^ 2) = N3.frac (84518027851885578721) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4312675416804303418701810257822136581703047020240386462237931958959601092099037290159273708520757601 : Int) * (84518027851885578721 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F01AtanP5 * (q11EdgeS004G029082F01AtanDown ^ 2)) = N3.frac (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F01AtanP5 * (q11EdgeS004G029082F01AtanDown ^ 2)) = q11EdgeS004G029082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F01AtanDown ^ 2) 5 q11EdgeS004G029082F01AtanP5 q11EdgeS004G029082F01AtanP6 q11EdgeS004G029082F01AtanP5_exact hBridge19
def q11EdgeS004G029082F01AtanSeries : QI := ⟨((315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231 : Rat) / (45045 * 2 ^ 507)), ((315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS004G029082F01AtanShifted : QI := ⟨((471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047 : Rat) / (4295825958251953125 * 2 ^ 507)), ((471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G029082F01AtanPositive : QI := ⟨((2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431 : Rat) / (4295825958251953125 * 2 ^ 507)), ((2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313 : Rat) / (4295825958251953125 * 2 ^ 507))⟩
def q11EdgeS004G029082F01AtanValue : QI := ⟨((1439366913777 : Rat) / 1099511627776), ((1439366913779 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cc386085a996b023 : q11EdgeS004G029082F01AtanSeries.lo = N3.frac (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9018caafb687ce29 : q11EdgeS004G029082F01AtanSeries.hi = N3.frac (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanSeries_exact : atser q11EdgeS004G029082F01AtanRatio = q11EdgeS004G029082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082F01AtanRatio q11EdgeS004G029082F01AtanDown q11EdgeS004G029082F01AtanUp q11EdgeS004G029082F01AtanH0 q11EdgeS004G029082F01AtanP6 q11EdgeS004G029082F01AtanSeries
    q11EdgeS004G029082F01AtanDown_exact q11EdgeS004G029082F01AtanUp_exact q11EdgeS004G029082F01AtanH0_exact q11EdgeS004G029082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F01AtanDown = N3.frac (9193368689) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082F01AtanUp = N3.frac (18386737379) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082F01AtanH0 = N3.frac (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ecb3e9b8f12c6385
  have hBridge7 : q11EdgeS004G029082F01AtanP6 = N3.frac (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0f9fec3220dfb46d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9193368689 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9193368689 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9193368689 : Int) * (8736974532816027015845678735641206061903536352854155369316008823826317283154400326920972262885492942530522104341067335077 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (80322228106581265764853769744196972147700966844702647755811026867412582485131211118086630179048967610190578340871559415137563204053 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanH0) = N3.frac (80322228106581265764853769744196972147700966844702647755811026867412582485131211118086630179048967610190578340871559415137563204053) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9193368689 : Int) * (364498820993608363338195810563558706825210873027751440112416235651764936667776917765780332171440002430018684769244608321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) = N3.frac (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) / (13 : Rat)) = N3.frac (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((80322228106581265764853769744196972147700966844702647755811026867412582485131211118086630179048967610190578340871559415137563204053 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanH0) - ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) / (13 : Rat))) = N3.frac (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((80322228106581265764853769744196972147700966844702647755811026867412582485131211118086630179048967610190578340871559415137563204053 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3350972048100054996641904882585996059740224235915684717604146060976181276349608311024852741436935898382217690242534572320350261169 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (315586750202821372523772337941718056755872894166137741613691183329908592002664923814420621165617408630108004000573852109892884340248834309194076208728777401 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanH0) + ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) / (13 : Rat))) = N3.frac (315586750202821372523772337941718056755872894166137741613691183329908592002664923814420621165617408630108004000573852109892884340248834309194076208728777401) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18386737379 : Int) * 549755813888 - (9193368689 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS004G029082F01AtanUp - q11EdgeS004G029082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((315586750202821372523772337941718056755872894166137741613691183329908592002664923814420621165617408630108004000573852109892884340248834309194076208728777401 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanH0) + ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F01AtanUp - q11EdgeS004G029082F01AtanDown)) = N3.frac (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082F01AtanSeries.lo = N3.frac (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc386085a996b023
  have hBridge52 : q11EdgeS004G029082F01AtanSeries.hi = N3.frac (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9018caafb687ce29
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanH0) - ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) / (13 : Rat))) = q11EdgeS004G029082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanH0) + ((q11EdgeS004G029082F01AtanDown * q11EdgeS004G029082F01AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F01AtanUp - q11EdgeS004G029082F01AtanDown)) = q11EdgeS004G029082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_9ec372498df65cfc : q11EdgeS004G029082F01AtanShifted.lo = N3.frac (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0780a5eb1cdec9b2 : q11EdgeS004G029082F01AtanShifted.hi = N3.frac (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanShifted_exact : atanS q11EdgeS004G029082F01AtanReduced = q11EdgeS004G029082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082F01AtanReduced q11EdgeS004G029082F01AtanRatio q11EdgeS004G029082F01AtanIndex q11EdgeS004G029082F01AtanSeries q11EdgeS004G029082F01AtanShifted
    q11EdgeS004G029082F01AtanIndex_exact q11EdgeS004G029082F01AtanRatio_exact q11EdgeS004G029082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082F01AtanSeries.lo = N3.frac (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cc386085a996b023
  have hBridge9 : q11EdgeS004G029082F01AtanSeries.hi = N3.frac (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9018caafb687ce29
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (315586750202821372523749115705424723374746165765301420660997183575953696307571927082218056229372305844512601771075694144117095571655453544607896181418876231 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G029082F01AtanSeries.lo) = N3.frac (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (315586750219986797749478376767717085957048819000420652177209692300910877799335440168807381707404418934367647047558032299390413799272937588548756483584959161 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G029082F01AtanSeries.hi) = N3.frac (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082F01AtanShifted.lo = N3.frac (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ec372498df65cfc
  have hBridge21 : q11EdgeS004G029082F01AtanShifted.hi = N3.frac (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0780a5eb1cdec9b2
  have hInt22 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G029082F01AtanSeries.lo) = q11EdgeS004G029082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G029082F01AtanSeries.hi) = q11EdgeS004G029082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_722ded8c00b329d0 : q11EdgeS004G029082F01AtanPositive.lo = N3.frac (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5f0ac1a5584ab3ea : q11EdgeS004G029082F01AtanPositive.hi = N3.frac (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS004G029082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F01AtanPositive_exact : atanP q11EdgeS004G029082F01AtanMagnitude = q11EdgeS004G029082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082F01AtanMagnitude q11EdgeS004G029082F01AtanReduced q11EdgeS004G029082F01AtanShifted q11EdgeS004G029082F01AtanPositive
    q11EdgeS004G029082F01AtanReduced_exact q11EdgeS004G029082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F01AtanMagnitude = N3.frac (1324393244825337874421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (1 : Int) * 354728662912500000000 < (1324393244825337874421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 969664581912837874420 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082F01AtanShifted.lo = N3.frac (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9ec372498df65cfc
  have hBridge24 : q11EdgeS004G029082F01AtanShifted.hi = N3.frac (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_0780a5eb1cdec9b2
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (471039989626692463494750403729002370851226006622793576622508685978625477882686080887216660693789703241269204679358161962181585981426843352566995496843862453558588619443049 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F01AtanShifted.hi) = N3.frac (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) - (471039989625055440974353557880436422319198080131258329993558399035977190684334614025146838928467156681650963177403096381666495893215008869040282194196263113338869783377047 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) = (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F01AtanShifted.lo) = N3.frac (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082F01AtanPositive.lo = N3.frac (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_722ded8c00b329d0
  have hBridge46 : q11EdgeS004G029082F01AtanPositive.hi = N3.frac (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f0ac1a5584ab3ea
  have hInt47 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F01AtanShifted.hi) = q11EdgeS004G029082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) = (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F01AtanShifted.lo) = q11EdgeS004G029082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082F01AtanValue_exact : atanI q11EdgeS004G029082F01AtanArgument = q11EdgeS004G029082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082F01AtanArgument q11EdgeS004G029082F01AtanMagnitude q11EdgeS004G029082F01AtanPositive q11EdgeS004G029082F01AtanValue
    q11EdgeS004G029082F01AtanMagnitude_exact q11EdgeS004G029082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F01AtanArgument = N3.frac (1324393244825337874421) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (1324393244825337874421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324393244825337874421 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F01AtanPositive.lo = N3.frac (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_722ded8c00b329d0
  have hBridge10 : q11EdgeS004G029082F01AtanPositive.hi = N3.frac (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313) (((4295825958251953125 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5f0ac1a5584ab3ea
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1439366913777 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) ≤ (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 742869281352122909861456037774543859041575767415361947571868060938349246350378916584444061496043364061367728012188902563482727943713273705295702669046951962030907857043456 rfl
  have hInt13 : (2356276047783036165652340493227223026723167647421631052025902242570277983321501132565982307531294201969506775056707889601567097546372484700057976668514407095206660371297431 : Int) * 1099511627776 < ((1439366913777 : Int)+1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1057056010794870626939619766590680796861727955289836458705901222214609089331366265602041550183892582702080644626067242439083084081548048683463861848329048037969092142956543 rfl
  have hBridge14 : (rdn q11EdgeS004G029082F01AtanPositive.lo) = N3.frac (1439366913777) 1099511627776 := root129_rdn_cert (1439366913777 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1439366913779 : Int)-1) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) < (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 742869295207829452731940366708293417964147190085765042826161540820710232548755702430662827027051128690259651941383844074130646017025870272182578272514342237953751030693887 rfl
  have hInt17 : (2356276047784673188181736965536523942939200952934992421934369048126452262551241445843816920975025474440057444617062634915899429497775599908597519031288313047370177029950313 : Int) * 1099511627776 ≤ (1439366913779 : Int) * ((4295825958251953125 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1057055996939164084069135437656931237939156532619433363451607742332248103132989479755822784652884818073188720696872300928435166008235452116576986244861657762046248969306112 rfl
  have hBridge18 : (rup q11EdgeS004G029082F01AtanPositive.hi) = N3.frac (1439366913779) 1099511627776 := root129_rup_cert (1439366913779 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082F01AtanValue.lo = N3.frac (1439366913777) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082F01AtanValue.hi = N3.frac (1439366913779) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1439366913777 : Int) * 1099511627776 = (1439366913777 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082F01AtanPositive.lo) = q11EdgeS004G029082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1439366913779 : Int) * 1099511627776 = (1439366913779 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082F01AtanPositive.hi) = q11EdgeS004G029082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082F01 : EV := ⟨⟨((570147505201 : Rat) / 274877906944), ((2280590020827 : Rat) / 1099511627776)⟩, ⟨((2768661989409 : Rat) / 2199023255552), ((2768661989421 : Rat) / 2199023255552)⟩, ⟨((1439366913777 : Rat) / 1099511627776), ((1439366913779 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082F01AtU_exact : edge q11EdgeS004G029082F01U q11EdgeS004G029082Y = q11EdgeS004G029082F01 := by
  refine q11Edge082_exact q11EdgeS004G029082F01U q11EdgeS004G029082Y q11EdgeS004G029082F01LogArgument q11EdgeS004G029082F01AtanArgument q11EdgeS004G029082F01LogValue q11EdgeS004G029082F01AtanValue q11EdgeS004G029082F01
    q11EdgeS004G029082F01LogArgument_exact q11EdgeS004G029082F01AtanArgument_exact q11EdgeS004G029082F01LogValue_exact q11EdgeS004G029082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F01U = N3.frac (1324393244825337874421) (389284149374231645000) := rfl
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
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (1324393244825337874421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1324393244825337874421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082F01LogValue.lo = N3.frac (2768661989409) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082F01LogValue.hi = N3.frac (2768661989421) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2768661989409 : Int) * (2199023255552 : Int) = (2768661989409 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) = N3.frac (2768661989409) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2768661989421 : Int) * (2199023255552 : Int) = (2768661989421 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) = N3.frac (2768661989421) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082F01AtanValue.lo = N3.frac (1439366913777) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082F01AtanValue.hi = N3.frac (1439366913779) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2768661989409 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (569638733857 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) - (1 : Rat)) = N3.frac (569638733857) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1324393244825337874421 : Int) * (569638733857 : Int) * (856044897491713935566480343040000 : Int) = (754425691111069283897406106971797 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) - (1 : Rat))) = N3.frac (754425691111069283897406106971797) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (1439366913777 : Int) * (2675140304661606048645251072 : Int) = (3191154379778793032471953125 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.lo) = N3.frac (3191154379778793032471953125) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((754425691111069283897406106971797 : Int) * 2675140304661606048645251072 + (3191154379778793032471953125 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (1775595092640283054288431106971797 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.lo)) = N3.frac (1775595092640283054288431106971797) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2768661989421 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (569638733869 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) - (1 : Rat)) = N3.frac (569638733869) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1324393244825337874421 : Int) * (569638733869 : Int) * (856044897491713935566480343040000 : Int) = (754425691126962002835310161464849 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) - (1 : Rat))) = N3.frac (754425691126962002835310161464849) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (1439366913779 : Int) * (2675140304661606048645251072 : Int) = (3191154379783227140758359375 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.hi) = N3.frac (3191154379783227140758359375) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((754425691126962002835310161464849 : Int) * 2675140304661606048645251072 + (3191154379783227140758359375 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (1775595092657594687877985161464849 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.hi)) = N3.frac (1775595092657594687877985161464849) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (2280590020804 : Int) * 856044897491713935566480343040000 ≤ (1775595092640283054288431106971797 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 209206918885742773143444989673472 rfl
  have hInt80 : (1775595092640283054288431106971797 : Int) * 1099511627776 < ((2280590020804 : Int)+1) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 646837978605971162423035353366527 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.lo))) = N3.frac (2280590020804) 1099511627776 := root129_rdn_cert (2280590020804 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((2280590020827 : Int)-1) * 856044897491713935566480343040000 < (1775595092657594687877985161464849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 410561601580292516277088445005823 rfl
  have hInt84 : (1775595092657594687877985161464849 : Int) * 1099511627776 ≤ (2280590020827 : Int) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 445483295911421419289391898034176 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.hi))) = N3.frac (2280590020827) 1099511627776 := root129_rup_cert (2280590020827 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082F01.g.lo = N3.frac (570147505201) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (2280590020804 : Int) * 274877906944 = (570147505201 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.lo))) = q11EdgeS004G029082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082F01.g.hi = N3.frac (2280590020827) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2280590020827 : Int) * 1099511627776 = (2280590020827 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F01AtanValue.hi))) = q11EdgeS004G029082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082F01.l.lo = N3.frac (2768661989409) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2768661989409 : Int) * 2199023255552 = (2768661989409 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.lo) = q11EdgeS004G029082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082F01.l.hi = N3.frac (2768661989421) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2768661989421 : Int) * 2199023255552 = (2768661989421 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F01LogValue.hi) = q11EdgeS004G029082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082F01.a.lo = N3.frac (1439366913777) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1439366913777 : Int) * 1099511627776 = (1439366913777 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082F01AtanValue.lo = q11EdgeS004G029082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082F01.a.hi = N3.frac (1439366913779) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1439366913779 : Int) * 1099511627776 = (1439366913779 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082F01AtanValue.hi = q11EdgeS004G029082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082F01_exact : edge (q11EdgeS004G029082X + frequencyEdge 1) q11EdgeS004G029082Y = q11EdgeS004G029082F01 := by
  rw [q11EdgeS004G029082F01U_exact]
  exact q11EdgeS004G029082F01AtU_exact

end Li2Lean.P0.Q11Data
end
