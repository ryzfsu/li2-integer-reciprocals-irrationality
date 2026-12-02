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
def q11EdgeS004G029082E0U : Rat := ((740467020763990406921 : Rat) / 389284149374231645000)
def q11EdgeS004G029082E0LogArgument : Rat := ((674123833130789853409098082707315164700241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082E0AtanArgument : Rat := ((740467020763990406921 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082E0U_exact : q11EdgeS004G029082X = q11EdgeS004G029082E0U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082E0U = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (740467020763990406921 : Int) * 389284149374231645000 = (740467020763990406921 : Int) * 389284149374231645000 := rfl
  have hBridge6 : q11EdgeS004G029082X = q11EdgeS004G029082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS004G029082E0LogArgument_exact : q11EdgeS004G029082E0U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082E0LogArgument := by
  have hBridge1 : q11EdgeS004G029082E0U = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (740467020763990406921 : Int) * (740467020763990406921 : Int) * (151542148954019096045439534119406025000000 : Int) = (548291408839099800426441832707315164700241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082E0U * q11EdgeS004G029082E0U) = N3.frac (548291408839099800426441832707315164700241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0U ^ 2) = (q11EdgeS004G029082E0U * q11EdgeS004G029082E0U) := pow_two q11EdgeS004G029082E0U
  have hBridge8 : (q11EdgeS004G029082E0U ^ 2) = N3.frac (548291408839099800426441832707315164700241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((548291408839099800426441832707315164700241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (674123833130789853409098082707315164700241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082E0U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (674123833130789853409098082707315164700241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082E0LogArgument = N3.frac (674123833130789853409098082707315164700241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (674123833130789853409098082707315164700241 : Int) * 151542148954019096045439534119406025000000 = (674123833130789853409098082707315164700241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082E0U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082E0AtanArgument_exact : q11EdgeS004G029082E0U / q11EdgeS004G029082Y = q11EdgeS004G029082E0AtanArgument := by
  have hBridge1 : q11EdgeS004G029082E0U = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (740467020763990406921 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (740467020763990406921 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082E0U / q11EdgeS004G029082Y) = N3.frac (740467020763990406921) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082E0AtanArgument = N3.frac (740467020763990406921) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (740467020763990406921 : Int) * 354728662912500000000 = (740467020763990406921 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082E0U / q11EdgeS004G029082Y) = q11EdgeS004G029082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082E0LogK : Int := 2
def q11EdgeS004G029082E0LogDown : Rat := ((611386830499 : Rat) / 549755813888)
def q11EdgeS004G029082E0LogUp : Rat := ((1222773660999 : Rat) / 1099511627776)
def q11EdgeS004G029082E0LogY : Rat := ((61631016611 : Rat) / 1161142644387)
theorem q11EdgeS004G029082E0LogK_exact : logRed q11EdgeS004G029082E0LogArgument = q11EdgeS004G029082E0LogK := by
  have hBridge1 : q11EdgeS004G029082E0LogArgument = N3.frac (674123833130789853409098082707315164700241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-26786625181065219423676513186253166106639 : Int) * 674123833130789853409098082707315164700241 + (119158284136358849839822317177328816970699 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082E0LogArgument.num = (674123833130789853409098082707315164700241 : Int) ∧ q11EdgeS004G029082E0LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (-26786625181065219423676513186253166106639) (119158284136358849839822317177328816970699) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 138 ≤ 674123833130789853409098082707315164700241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (674123833130789853409098082707315164700241 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 674123833130789853409098082707315164700241 = 138 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (674123833130789853409098082707315164700241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (674123833130789853409098082707315164700241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082E0LogArgument / pow2z (2 : Int)) = N3.frac (674123833130789853409098082707315164700241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (606168595816076384181758136477624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606168595816076384181758136477624099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (674123833130789853409098082707315164700241 : Int) * 3 ≤ (4 : Int) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 402302883871935976499738297788550905899277 rfl
  have hBridge42 : (q11EdgeS004G029082E0LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (606168595816076384181758136477624100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 606168595816076384181758136477624099999999 rfl
  have hInt45 : (2 : Int) * 606168595816076384181758136477624100000000 ≤ (674123833130789853409098082707315164700241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 810034307760216791863777975166697294100723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (138 : Int) - 136 = 2 := rfl
  have he : (Nat.log2 q11EdgeS004G029082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 674123833130789853409098082707315164700241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082E0LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS004G029082E0LogDown_exact : rdn (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK) = q11EdgeS004G029082E0LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G029082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogArgument = N3.frac (674123833130789853409098082707315164700241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (674123833130789853409098082707315164700241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (674123833130789853409098082707315164700241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK) = N3.frac (674123833130789853409098082707315164700241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606168595816076384181758136477624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1222773660998 : Int) * 606168595816076384181758136477624100000000 ≤ (674123833130789853409098082707315164700241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 190684276483122576642224656336665209494016 rfl
  have hInt18 : (674123833130789853409098082707315164700241 : Int) * 1099511627776 < ((1222773660998 : Int)+1) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 415484319332953807539533480140958890505983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK)) = N3.frac (1222773660998) 1099511627776 := root129_rdn_cert (1222773660998 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082E0LogDown = N3.frac (611386830499) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1222773660998 : Int) * 549755813888 = (611386830499 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK)) = q11EdgeS004G029082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082E0LogUp_exact : rup (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK) = q11EdgeS004G029082E0LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082E0LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G029082E0LogK]
  have hBridge8 : pow2z q11EdgeS004G029082E0LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogArgument = N3.frac (674123833130789853409098082707315164700241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (606168595816076384181758136477624100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (674123833130789853409098082707315164700241 : Int) * 1 * (606168595816076384181758136477624100000000 : Int) = (674123833130789853409098082707315164700241 : Int) * 151542148954019096045439534119406025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK) = N3.frac (674123833130789853409098082707315164700241) (606168595816076384181758136477624100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (606168595816076384181758136477624100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1222773660999 : Int)-1) * 606168595816076384181758136477624100000000 < (674123833130789853409098082707315164700241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 190684276483122576642224656336665209494015 rfl
  have hInt18 : (674123833130789853409098082707315164700241 : Int) * 1099511627776 ≤ (1222773660999 : Int) * 606168595816076384181758136477624100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 415484319332953807539533480140958890505984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK)) = N3.frac (1222773660999) 1099511627776 := root129_rup_cert (1222773660999 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082E0LogUp = N3.frac (1222773660999) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1222773660999 : Int) * 1099511627776 = (1222773660999 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082E0LogArgument / pow2z q11EdgeS004G029082E0LogK)) = q11EdgeS004G029082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082E0LogY_exact : logCoordinate q11EdgeS004G029082E0LogDown = q11EdgeS004G029082E0LogY := by
  have hBridge1 : q11EdgeS004G029082E0LogDown = N3.frac (611386830499) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((611386830499 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (61631016611 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082E0LogDown - (1 : Rat)) = N3.frac (61631016611) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((611386830499 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1161142644387 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082E0LogDown + (1 : Rat)) = N3.frac (1161142644387) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (61631016611 : Int) * 549755813888 * (1161142644387 : Int) = (61631016611 : Int) * 549755813888 * (1161142644387 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082E0LogDown - (1 : Rat)) / (q11EdgeS004G029082E0LogDown + (1 : Rat))) = N3.frac (61631016611) (1161142644387) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082E0LogDown = ((q11EdgeS004G029082E0LogDown - (1 : Rat)) / (q11EdgeS004G029082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082E0LogDown = N3.frac (61631016611) (1161142644387) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt23 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (61631016611 : Int) * 1161142644387 = (61631016611 : Int) * 1161142644387 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082E0LogDown = q11EdgeS004G029082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082E0LogH0 : Rat := ((572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116 : Rat) / 571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955)
def q11EdgeS004G029082E0LogH1 : Rat := ((141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041 : Rat) / 424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195)
def q11EdgeS004G029082E0LogH2 : Rat := ((63031538008985229884094758783185785741400016066093944171591606633777377056 : Rat) / 314523374755724738768741168541748288491103367797690331953194053515283023155)
def q11EdgeS004G029082E0LogH3 : Rat := ((6679846886193268654189221265620713959945392478285 : Rat) / 46656458677566330241133976226633514854040703421599)
def q11EdgeS004G029082E0LogH4 : Rat := ((550554077282627214444124 : Rat) / 4943591548918128856221153)
def q11EdgeS004G029082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082E0LogP1 : Rat := ((3798382208505357925321 : Rat) / 1348252240614035142605769)
def q11EdgeS004G029082E0LogP2 : Rat := ((14427707401890040368677544810220745412953041 : Rat) / 1817784104320766113290934138700007072235352081361)
def q11EdgeS004G029082E0LogP3 : Rat := ((54801947104860191188544132651153037926791610251818604199757851161 : Rat) / 2450831491603049912483697417208428222008597671150833755479434183235971609)
def q11EdgeS004G029082E0LogP4 : Rat := ((208158740874552658830507735539737637965308573589328021074522183943874228601304071147681 : Rat) / 3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321)
def q11EdgeS004G029082E0LogP5 : Rat := ((790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601 : Rat) / 4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849)
def q11EdgeS004G029082E0LogP6 : Rat := ((3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921 : Rat) / 6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881)
theorem q11EdgeS004G029082E0LogH6_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 6 0 = q11EdgeS004G029082E0LogH6 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082E0LogH5_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 5 1 = q11EdgeS004G029082E0LogH5 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3798382208505357925321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1348252240614035142605769 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH6)) = q11EdgeS004G029082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 5 0 q11EdgeS004G029082E0LogH6 q11EdgeS004G029082E0LogH5 q11EdgeS004G029082E0LogH6_exact hBridge32
theorem q11EdgeS004G029082E0LogH4_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 4 2 = q11EdgeS004G029082E0LogH4 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH4 = N3.frac (550554077282627214444124) (4943591548918128856221153) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14830774646754386568663459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3798382208505357925321 : Int) * (1 : Int) * (14830774646754386568663459 : Int) = (3798382208505357925321 : Int) * 1348252240614035142605769 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH5) = N3.frac (3798382208505357925321) (14830774646754386568663459) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14830774646754386568663459 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (4943591548918128856221153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14830774646754386568663459 + (3798382208505357925321 : Int) * 9) * (4943591548918128856221153 : Int) = (550554077282627214444124 : Int) * 9 * 14830774646754386568663459 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH5)) = N3.frac (550554077282627214444124) (4943591548918128856221153) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (4943591548918128856221153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4943591548918128856221153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (550554077282627214444124 : Int) * 4943591548918128856221153 = (550554077282627214444124 : Int) * 4943591548918128856221153 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH5)) = q11EdgeS004G029082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 4 1 q11EdgeS004G029082E0LogH5 q11EdgeS004G029082E0LogH4 q11EdgeS004G029082E0LogH5_exact hBridge32
theorem q11EdgeS004G029082E0LogH3_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 3 3 = q11EdgeS004G029082E0LogH3 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH3 = N3.frac (6679846886193268654189221265620713959945392478285) (46656458677566330241133976226633514854040703421599) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E0LogH4 = N3.frac (550554077282627214444124) (4943591548918128856221153) := rfl
  have hInt19 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4943591548918128856221153 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (6665208382509475748733425175233359264862957631657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3798382208505357925321 : Int) * (550554077282627214444124 : Int) * (6665208382509475748733425175233359264862957631657 : Int) = (2091214811970415065113727198193527868919263804 : Int) * 1348252240614035142605769 * 4943591548918128856221153 := rfl
  have hBridge23 : ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH4) = N3.frac (2091214811970415065113727198193527868919263804) (6665208382509475748733425175233359264862957631657) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6665208382509475748733425175233359264862957631657 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46656458677566330241133976226633514854040703421599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 6665208382509475748733425175233359264862957631657 + (2091214811970415065113727198193527868919263804 : Int) * 7) * (46656458677566330241133976226633514854040703421599 : Int) = (6679846886193268654189221265620713959945392478285 : Int) * 7 * 6665208382509475748733425175233359264862957631657 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH4)) = N3.frac (6679846886193268654189221265620713959945392478285) (46656458677566330241133976226633514854040703421599) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46656458677566330241133976226633514854040703421599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46656458677566330241133976226633514854040703421599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (6679846886193268654189221265620713959945392478285 : Int) * 46656458677566330241133976226633514854040703421599 = (6679846886193268654189221265620713959945392478285 : Int) * 46656458677566330241133976226633514854040703421599 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH4)) = q11EdgeS004G029082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 3 2 q11EdgeS004G029082E0LogH4 q11EdgeS004G029082E0LogH3 q11EdgeS004G029082E0LogH4_exact hBridge32
theorem q11EdgeS004G029082E0LogH2_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 2 4 = q11EdgeS004G029082E0LogH2 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH2 = N3.frac (63031538008985229884094758783185785741400016066093944171591606633777377056) (314523374755724738768741168541748288491103367797690331953194053515283023155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E0LogH3 = N3.frac (6679846886193268654189221265620713959945392478285) (46656458677566330241133976226633514854040703421599) := rfl
  have hInt19 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46656458677566330241133976226633514854040703421599 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62904674951144947753748233708349657698220673559538066390638810703056604631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3798382208505357925321 : Int) * (6679846886193268654189221265620713959945392478285 : Int) * (62904674951144947753748233708349657698220673559538066390638810703056604631 : Int) = (25372611568056426069305014967225608635868501311175556190559186144154485 : Int) * 1348252240614035142605769 * 46656458677566330241133976226633514854040703421599 := rfl
  have hBridge23 : ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH3) = N3.frac (25372611568056426069305014967225608635868501311175556190559186144154485) (62904674951144947753748233708349657698220673559538066390638810703056604631) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62904674951144947753748233708349657698220673559538066390638810703056604631 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (314523374755724738768741168541748288491103367797690331953194053515283023155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62904674951144947753748233708349657698220673559538066390638810703056604631 + (25372611568056426069305014967225608635868501311175556190559186144154485 : Int) * 5) * (314523374755724738768741168541748288491103367797690331953194053515283023155 : Int) = (63031538008985229884094758783185785741400016066093944171591606633777377056 : Int) * 5 * 62904674951144947753748233708349657698220673559538066390638810703056604631 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH3)) = N3.frac (63031538008985229884094758783185785741400016066093944171591606633777377056) (314523374755724738768741168541748288491103367797690331953194053515283023155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (314523374755724738768741168541748288491103367797690331953194053515283023155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (314523374755724738768741168541748288491103367797690331953194053515283023155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (63031538008985229884094758783185785741400016066093944171591606633777377056 : Int) * 314523374755724738768741168541748288491103367797690331953194053515283023155 = (63031538008985229884094758783185785741400016066093944171591606633777377056 : Int) * 314523374755724738768741168541748288491103367797690331953194053515283023155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH3)) = q11EdgeS004G029082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 2 3 q11EdgeS004G029082E0LogH3 q11EdgeS004G029082E0LogH2 q11EdgeS004G029082E0LogH3_exact hBridge32
theorem q11EdgeS004G029082E0LogH1_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 1 5 = q11EdgeS004G029082E0LogH1 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH1 = N3.frac (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041) (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E0LogH2 = N3.frac (63031538008985229884094758783185785741400016066093944171591606633777377056) (314523374755724738768741168541748288491103367797690331953194053515283023155) := rfl
  have hInt19 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (314523374755724738768741168541748288491103367797690331953194053515283023155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3798382208505357925321 : Int) * (63031538008985229884094758783185785741400016066093944171591606633777377056 : Int) * (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) = (239417872548058728604547964778862994713474621177536525535036161318712295197360695558405306834976 : Int) * 1348252240614035142605769 * 314523374755724738768741168541748288491103367797690331953194053515283023155 := rfl
  have hBridge23 : ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH2) = N3.frac (239417872548058728604547964778862994713474621177536525535036161318712295197360695558405306834976) (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 + (239417872548058728604547964778862994713474621177536525535036161318712295197360695558405306834976 : Int) * 3) * (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) = (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041 : Int) * 3 * 424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH2)) = N3.frac (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041) (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041 : Int) * 424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 = (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041 : Int) * 424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH2)) = q11EdgeS004G029082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 1 4 q11EdgeS004G029082E0LogH2 q11EdgeS004G029082E0LogH1 q11EdgeS004G029082E0LogH2_exact hBridge32
theorem q11EdgeS004G029082E0LogH0_exact : hsum (q11EdgeS004G029082E0LogY ^ 2) 0 6 = q11EdgeS004G029082E0LogH0 := by
  have hBridge1 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt2 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge6 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge8 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082E0LogH0 = N3.frac (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116) (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082E0LogH1 = N3.frac (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041) (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195) := rfl
  have hInt19 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (3798382208505357925321 : Int) * (141591699452512637775054310615381253441472223915523469204047590850320689929686506061248136861362041 : Int) * (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) = (537819392072461831697911357861704304109513841677535334808887190233763625451072321751116791398388188981001113646022140161 : Int) * 1348252240614035142605769 * 424056844739893737139349287951807171340276247883037798035537664067005932903467436097069194663581195 := rfl
  have hBridge23 : ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH1) = N3.frac (537819392072461831697911357861704304109513841677535334808887190233763625451072321751116791398388188981001113646022140161) (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 + (537819392072461831697911357861704304109513841677535334808887190233763625451072321751116791398388188981001113646022140161 : Int) * 1) * (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) = (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116 : Int) * 1 * 571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH1)) = N3.frac (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116) (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116 : Int) * 571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 = (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116 : Int) * 571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082E0LogY ^ 2) * q11EdgeS004G029082E0LogH1)) = q11EdgeS004G029082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 0 5 q11EdgeS004G029082E0LogH1 q11EdgeS004G029082E0LogH0 q11EdgeS004G029082E0LogH1_exact hBridge32
theorem q11EdgeS004G029082E0LogP0_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082E0LogP0 := by
  have hBridge1 : q11EdgeS004G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082E0LogP1_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082E0LogP1 := by
  have hBridge1 : q11EdgeS004G029082E0LogP1 = N3.frac (3798382208505357925321) (1348252240614035142605769) := rfl
  have hBridge2 : q11EdgeS004G029082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt4 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge8 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge10 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (3798382208505357925321 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1 * 1348252240614035142605769 := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogP0 * (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3798382208505357925321 : Int) * 1348252240614035142605769 = (3798382208505357925321 : Int) * 1348252240614035142605769 := rfl
  have hBridge19 : (q11EdgeS004G029082E0LogP0 * (q11EdgeS004G029082E0LogY ^ 2)) = q11EdgeS004G029082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 0 q11EdgeS004G029082E0LogP0 q11EdgeS004G029082E0LogP1 q11EdgeS004G029082E0LogP0_exact hBridge19
theorem q11EdgeS004G029082E0LogP2_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082E0LogP2 := by
  have hBridge1 : q11EdgeS004G029082E0LogP2 = N3.frac (14427707401890040368677544810220745412953041) (1817784104320766113290934138700007072235352081361) := rfl
  have hBridge2 : q11EdgeS004G029082E0LogP1 = N3.frac (3798382208505357925321) (1348252240614035142605769) := rfl
  have hBridge3 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt4 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge8 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge10 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge9.trans hBridge8
  have hInt11 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1817784104320766113290934138700007072235352081361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3798382208505357925321 : Int) * (3798382208505357925321 : Int) * (1817784104320766113290934138700007072235352081361 : Int) = (14427707401890040368677544810220745412953041 : Int) * 1348252240614035142605769 * 1348252240614035142605769 := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogP1 * (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (14427707401890040368677544810220745412953041) (1817784104320766113290934138700007072235352081361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1817784104320766113290934138700007072235352081361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1817784104320766113290934138700007072235352081361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14427707401890040368677544810220745412953041 : Int) * 1817784104320766113290934138700007072235352081361 = (14427707401890040368677544810220745412953041 : Int) * 1817784104320766113290934138700007072235352081361 := rfl
  have hBridge19 : (q11EdgeS004G029082E0LogP1 * (q11EdgeS004G029082E0LogY ^ 2)) = q11EdgeS004G029082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 1 q11EdgeS004G029082E0LogP1 q11EdgeS004G029082E0LogP2 q11EdgeS004G029082E0LogP1_exact hBridge19
theorem q11EdgeS004G029082E0LogP3_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082E0LogP3 := by
  have hBridge1 : q11EdgeS004G029082E0LogP3 = N3.frac (54801947104860191188544132651153037926791610251818604199757851161) (2450831491603049912483697417208428222008597671150833755479434183235971609) := rfl
  have hBridge2 : q11EdgeS004G029082E0LogP2 = N3.frac (14427707401890040368677544810220745412953041) (1817784104320766113290934138700007072235352081361) := rfl
  have hBridge3 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt4 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge8 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge10 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge9.trans hBridge8
  have hInt11 : (1817784104320766113290934138700007072235352081361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2450831491603049912483697417208428222008597671150833755479434183235971609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14427707401890040368677544810220745412953041 : Int) * (3798382208505357925321 : Int) * (2450831491603049912483697417208428222008597671150833755479434183235971609 : Int) = (54801947104860191188544132651153037926791610251818604199757851161 : Int) * 1817784104320766113290934138700007072235352081361 * 1348252240614035142605769 := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogP2 * (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (54801947104860191188544132651153037926791610251818604199757851161) (2450831491603049912483697417208428222008597671150833755479434183235971609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2450831491603049912483697417208428222008597671150833755479434183235971609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2450831491603049912483697417208428222008597671150833755479434183235971609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (54801947104860191188544132651153037926791610251818604199757851161 : Int) * 2450831491603049912483697417208428222008597671150833755479434183235971609 = (54801947104860191188544132651153037926791610251818604199757851161 : Int) * 2450831491603049912483697417208428222008597671150833755479434183235971609 := rfl
  have hBridge19 : (q11EdgeS004G029082E0LogP2 * (q11EdgeS004G029082E0LogY ^ 2)) = q11EdgeS004G029082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 2 q11EdgeS004G029082E0LogP2 q11EdgeS004G029082E0LogP3 q11EdgeS004G029082E0LogP2_exact hBridge19
theorem q11EdgeS004G029082E0LogP4_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082E0LogP4 := by
  have hBridge1 : q11EdgeS004G029082E0LogP4 = N3.frac (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681) (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321) := rfl
  have hBridge2 : q11EdgeS004G029082E0LogP3 = N3.frac (54801947104860191188544132651153037926791610251818604199757851161) (2450831491603049912483697417208428222008597671150833755479434183235971609) := rfl
  have hBridge3 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt4 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge8 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge10 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge9.trans hBridge8
  have hInt11 : (2450831491603049912483697417208428222008597671150833755479434183235971609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (54801947104860191188544132651153037926791610251818604199757851161 : Int) * (3798382208505357925321 : Int) * (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 : Int) = (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681 : Int) * 2450831491603049912483697417208428222008597671150833755479434183235971609 * 1348252240614035142605769 := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogP3 * (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681) (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681 : Int) * 3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 = (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681 : Int) * 3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 := rfl
  have hBridge19 : (q11EdgeS004G029082E0LogP3 * (q11EdgeS004G029082E0LogY ^ 2)) = q11EdgeS004G029082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 3 q11EdgeS004G029082E0LogP3 q11EdgeS004G029082E0LogP4 q11EdgeS004G029082E0LogP3_exact hBridge19
theorem q11EdgeS004G029082E0LogP5_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082E0LogP5 := by
  have hBridge1 : q11EdgeS004G029082E0LogP5 = N3.frac (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601) (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849) := rfl
  have hBridge2 : q11EdgeS004G029082E0LogP4 = N3.frac (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681) (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321) := rfl
  have hBridge3 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt4 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge8 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge10 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge9.trans hBridge8
  have hInt11 : (3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (208158740874552658830507735539737637965308573589328021074522183943874228601304071147681 : Int) * (3798382208505357925321 : Int) * (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 : Int) = (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601 : Int) * 3304339049921249899787137308715380555898256477010684140536657122600046230416629372184954763612321 * 1348252240614035142605769 := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogP4 * (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601) (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601 : Int) * 4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 = (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601 : Int) * 4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 := rfl
  have hBridge19 : (q11EdgeS004G029082E0LogP4 * (q11EdgeS004G029082E0LogY ^ 2)) = q11EdgeS004G029082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 4 q11EdgeS004G029082E0LogP4 q11EdgeS004G029082E0LogP5 q11EdgeS004G029082E0LogP4_exact hBridge19
theorem q11EdgeS004G029082E0LogP6_exact : (q11EdgeS004G029082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082E0LogP6 := by
  have hBridge1 : q11EdgeS004G029082E0LogP6 = N3.frac (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921) (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881) := rfl
  have hBridge2 : q11EdgeS004G029082E0LogP5 = N3.frac (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601) (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849) := rfl
  have hBridge3 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hInt4 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge8 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge10 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge9.trans hBridge8
  have hInt11 : (4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (790666457882777848686690243071058440448776958026367598445990768590466236518184327118231955929911045560330601 : Int) * (3798382208505357925321 : Int) * (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 : Int) = (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921 : Int) * 4455082527804777300723989332628109614616970424812395613790628867231326287872557729098906095003192986546415820383254079849 * 1348252240614035142605769 := rfl
  have hBridge15 : (q11EdgeS004G029082E0LogP5 * (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921) (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921 : Int) * 6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 = (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921 : Int) * 6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 := rfl
  have hBridge19 : (q11EdgeS004G029082E0LogP5 * (q11EdgeS004G029082E0LogY ^ 2)) = q11EdgeS004G029082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0LogY ^ 2) 5 q11EdgeS004G029082E0LogP5 q11EdgeS004G029082E0LogP6 q11EdgeS004G029082E0LogP5_exact hBridge19
def q11EdgeS004G029082E0LogPositive : QI := ⟨((820538054061 : Rat) / 549755813888), ((1641076108123 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082E0LogPositive_exact : logPos q11EdgeS004G029082E0LogArgument q11EdgeS004G029082E0LogK = q11EdgeS004G029082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082E0LogArgument q11EdgeS004G029082E0LogK q11EdgeS004G029082E0LogDown q11EdgeS004G029082E0LogUp q11EdgeS004G029082E0LogY q11EdgeS004G029082E0LogH0 q11EdgeS004G029082E0LogP6 q11EdgeS004G029082E0LogPositive
    q11EdgeS004G029082E0LogDown_exact q11EdgeS004G029082E0LogUp_exact q11EdgeS004G029082E0LogY_exact q11EdgeS004G029082E0LogH0_exact q11EdgeS004G029082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E0LogDown = N3.frac (611386830499) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082E0LogUp = N3.frac (1222773660999) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082E0LogY = N3.frac (61631016611) (1161142644387) := rfl
  have hBridge7 : q11EdgeS004G029082E0LogH0 = N3.frac (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116) (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955) := rfl
  have hBridge8 : q11EdgeS004G029082E0LogP6 = N3.frac (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921) (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (611386830499 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 611386830498 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1161142644387 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1161142644386 rfl
  have hInt15 : (0 : Int) * 1161142644387 ≤ (61631016611 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 61631016611 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G029082E0LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (61631016611 : Int) * (572273410460352215424609875711802438179954051692601639104606258484920637235762647556110732316808154795771031396163629054116 : Int) * (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) = (35269792066115588545744781668188741516219048767083484285461815483298703486493992854783999097972577902718423748529563143908265413920876 : Int) * 1161142644387 * 571735591068279753592911964353940733875844537850924103769797371294686873610311575234359615525409766606790030282517606913955 := rfl
  have hBridge21 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0) = N3.frac (35269792066115588545744781668188741516219048767083484285461815483298703486493992854783999097972577902718423748529563143908265413920876) (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (35269792066115588545744781668188741516219048767083484285461815483298703486493992854783999097972577902718423748529563143908265413920876 : Int) * (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) = (70539584132231177091489563336377483032438097534166968570923630966597406972987985709567998195945155805436847497059126287816530827841752 : Int) * 1 * 663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) = N3.frac (70539584132231177091489563336377483032438097534166968570923630966597406972987985709567998195945155805436847497059126287816530827841752) (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (6974490379479658420410021671089764188793959448510744989512345213534136621575476693608611109796205330259423654791952868399635594688608679670347777665898280947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (61631016611 : Int) * (3003253406483894290844584825516945105713425221772457232485014412710635309700587445377272692063542310401420894708797588460229047921 : Int) * (6974490379479658420410021671089764188793959448510744989512345213534136621575476693608611109796205330259423654791952868399635594688608679670347777665898280947 : Int) = (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * 1161142644387 * 6006575000233230513683348505366157508221923931706758009605777482595584299125082835082925481306423510351961336014581711772866790199903494254048881 := rfl
  have hBridge31 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) = N3.frac (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731) (6974490379479658420410021671089764188793959448510744989512345213534136621575476693608611109796205330259423654791952868399635594688608679670347777665898280947) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1161142644387 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (61631016611 : Int) * (61631016611 : Int) * (1348252240614035142605769 : Int) = (3798382208505357925321 : Int) * 1161142644387 * 1161142644387 := rfl
  have hBridge36 : (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) = N3.frac (3798382208505357925321) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G029082E0LogY ^ 2) = (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogY) := pow_two q11EdgeS004G029082E0LogY
  have hBridge38 : (q11EdgeS004G029082E0LogY ^ 2) = N3.frac (3798382208505357925321) (1348252240614035142605769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1348252240614035142605769 - (3798382208505357925321 : Int) * 1) * (1348252240614035142605769 : Int) = (1344453858405529784680448 : Int) * 1 * 1348252240614035142605769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2)) = N3.frac (1344453858405529784680448) (1348252240614035142605769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (6974490379479658420410021671089764188793959448510744989512345213534136621575476693608611109796205330259423654791952868399635594688608679670347777665898280947 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1348252240614035142605769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6954841400325177539953135892260898803586041003396726201553940669860960741078453554802558576795056161027281212852972099281103229360509919759680580414261428224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1344453858405529784680448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * 1348252240614035142605769 * (6954841400325177539953135892260898803586041003396726201553940669860960741078453554802558576795056161027281212852972099281103229360509919759680580414261428224 : Int) = (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * 6974490379479658420410021671089764188793959448510744989512345213534136621575476693608611109796205330259423654791952868399635594688608679670347777665898280947 * (1344453858405529784680448 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))) = N3.frac (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731) (6954841400325177539953135892260898803586041003396726201553940669860960741078453554802558576795056161027281212852972099281103229360509919759680580414261428224) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6954841400325177539953135892260898803586041003396726201553940669860960741078453554802558576795056161027281212852972099281103229360509919759680580414261428224 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * (3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 : Int) = (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * 1 * 6954841400325177539953135892260898803586041003396726201553940669860960741078453554802558576795056161027281212852972099281103229360509919759680580414261428224 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2)))) = N3.frac (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731) (3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS004G029082E0LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082E0LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS004G029082E0LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G029082E0LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1222773660999 : Int) * 549755813888 - (611386830499 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G029082E0LogUp - q11EdgeS004G029082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1222773660998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (611386830499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1222773660998 : Int) = (1 : Int) * 1099511627776 * (611386830499 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G029082E0LogUp - q11EdgeS004G029082E0LogDown) / q11EdgeS004G029082E0LogDown) = N3.frac (1) (1222773660998) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((70539584132231177091489563336377483032438097534166968570923630966597406972987985709567998195945155805436847497059126287816530827841752 : Int) * 3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 - (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * 663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585) * (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) = (142255824085349464568668802943149719423235513387714628161586259603362506006396749363053011340627947166945079526984999297831702764961757690412537830938832640909 : Int) * 663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 * 3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) = N3.frac (142255824085349464568668802943149719423235513387714628161586259603362506006396749363053011340627947166945079526984999297831702764961757690412537830938832640909) (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G029082E0LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((142255824085349464568668802943149719423235513387714628161586259603362506006396749363053011340627947166945079526984999297831702764961757690412537830938832640909 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120) * (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 : Int) = (190566671048925997707011316817798416457901383015064583628546169123219205721752382912898998811576094849773642523931717844725104940826591026202676991468478394632653513695732733 : Int) * 1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogK : Rat) * L2.lo)) = N3.frac (190566671048925997707011316817798416457901383015064583628546169123219205721752382912898998811576094849773642523931717844725104940826591026202676991468478394632653513695732733) (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((70539584132231177091489563336377483032438097534166968570923630966597406972987985709567998195945155805436847497059126287816530827841752 : Int) * 3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 + (185093560582051224143010672600833380472199260848764670557571012078343574308520034282504748446444863999851289239800386182229118365283866015731 : Int) * 663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585) * (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) = (142255824085349607090710451122592309541453416029417591755017113152158835336076049687605228901054344695601383289530279183324417411259118006833679099515664753779 : Int) * 663866576103186811361966562589625425756873558423131927842900515208274002267014828218619823233694916789564663791910302787956703072720585 * 3477420700162588769976567946130449401793020501698363100776970334930480370539226777401279288397528080513640606426486049640551614680254959879840290207130714112 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) = N3.frac (142255824085349607090710451122592309541453416029417591755017113152158835336076049687605228901054344695601383289530279183324417411259118006833679099515664753779) (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1222773660998 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((142255824085349607090710451122592309541453416029417591755017113152158835336076049687605228901054344695601383289530279183324417411259118006833679099515664753779 : Int) * 1222773660998 + (1 : Int) * 1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120) * (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) = (142255824086444500620286393193444725901607519686063677379580759984790652118898867275449270583004820245955055212545685856628797609597574965180425066486924207219 : Int) * 1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 * 1222773660998 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogUp - q11EdgeS004G029082E0LogDown) / q11EdgeS004G029082E0LogDown)) = N3.frac (142255824086444500620286393193444725901607519686063677379580759984790652118898867275449270583004820245955055212545685856628797609597574965180425066486924207219) (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G029082E0LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((142255824086444500620286393193444725901607519686063677379580759984790652118898867275449270583004820245955055212545685856628797609597574965180425066486924207219 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120) * (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 : Int) = (190566671049030428483063334429246723479162022550669966095565739108392992428686394855790379992119238856274741227089789666013461541739086785498246600047340383216931336520162307 : Int) * 1338806969562596676440978659260223019690312893153869793799133578948234942657602309299492526033048310997751633474197129111612371651898159553738511729745324933120 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogUp - q11EdgeS004G029082E0LogDown) / q11EdgeS004G029082E0LogDown)) + ((q11EdgeS004G029082E0LogK : Rat) * L2.hi)) = N3.frac (190566671049030428483063334429246723479162022550669966095565739108392992428686394855790379992119238856274741227089789666013461541739086785498246600047340383216931336520162307) (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1641076108122 : Int) * 127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 ≤ (190566671048925997707011316817798416457901383015064583628546169123219205721752382912898998811576094849773642523931717844725104940826591026202676991468478394632653513695732733 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6027479250139283482514381988145403228124687123540328087954532085156883969933918217834215603499237350136896024741398635830526648893886564230121957704902405801006845875191808 rfl
  have hInt114 : (190566671048925997707011316817798416457901383015064583628546169123219205721752382912898998811576094849773642523931717844725104940826591026202676991468478394632653513695732733 : Int) * 1099511627776 < ((1641076108122 : Int)+1) * 127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121651102899613970114838471716328380235383241071828419031866404017541913509466936779752275602960600658529298268681026549526793340491542775535284815838009594198993154124808191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogK : Rat) * L2.lo))) = N3.frac (1641076108122) 1099511627776 := root129_rdn_cert (1641076108122 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1641076108123 : Int)-1) * 127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 < (190566671049030428483063334429246723479162022550669966095565739108392992428686394855790379992119238856274741227089789666013461541739086785498246600047340383216931336520162307 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120850331817004086295061927813841018580379473023278357733936940472003021516660791997719021988300598791911076083019334381083145890662709997889841091656541140906893613289439231 rfl
  have hInt118 : (190566671049030428483063334429246723479162022550669966095565739108392992428686394855790379992119238856274741227089789666013461541739086785498246600047340383216931336520162307 : Int) * 1099511627776 ≤ (1641076108123 : Int) * 127678582149753253597352853704473783463507928195368747119820936102698797479400854997586491206459838008666194293422425185357319989385429339765406773542912000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6828250332749167302290925890632764883128455172090389385883995630695775962740062999867469218159239216755118210403090804274174098722719341875565681886370859093106386710560768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogUp - q11EdgeS004G029082E0LogDown) / q11EdgeS004G029082E0LogDown)) + ((q11EdgeS004G029082E0LogK : Rat) * L2.hi))) = N3.frac (1641076108123) 1099511627776 := root129_rup_cert (1641076108123 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G029082E0LogPositive.lo = N3.frac (820538054061) (549755813888) := rfl
  have hBridge121 : q11EdgeS004G029082E0LogPositive.hi = N3.frac (1641076108123) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1641076108122 : Int) * 549755813888 = (820538054061 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogK : Rat) * L2.lo))) = q11EdgeS004G029082E0LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1641076108123 : Int) * 1099511627776 = (1641076108123 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082E0LogY * q11EdgeS004G029082E0LogP6) / ((1 : Rat) - (q11EdgeS004G029082E0LogY ^ 2))))) + ((q11EdgeS004G029082E0LogUp - q11EdgeS004G029082E0LogDown) / q11EdgeS004G029082E0LogDown)) + ((q11EdgeS004G029082E0LogK : Rat) * L2.hi))) = q11EdgeS004G029082E0LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G029082E0LogValue : QI := ⟨((820538054061 : Rat) / 549755813888), ((1641076108123 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082E0LogValue_exact : logI q11EdgeS004G029082E0LogArgument = q11EdgeS004G029082E0LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082E0LogArgument q11EdgeS004G029082E0LogK q11EdgeS004G029082E0LogPositive q11EdgeS004G029082E0LogValue q11EdgeS004G029082E0LogK_exact q11EdgeS004G029082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E0LogArgument = N3.frac (674123833130789853409098082707315164700241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (674123833130789853409098082707315164700241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 674123833130789853409098082707315164700240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082E0LogPositive.lo = N3.frac (820538054061) (549755813888) := rfl
  have hBridge10 : q11EdgeS004G029082E0LogPositive.hi = N3.frac (1641076108123) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082E0LogValue.lo = N3.frac (820538054061) (549755813888) := rfl
  have hBridge12 : q11EdgeS004G029082E0LogValue.hi = N3.frac (1641076108123) (1099511627776) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (820538054061 : Int) * 549755813888 = (820538054061 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS004G029082E0LogPositive.lo = q11EdgeS004G029082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1641076108123 : Int) * 1099511627776 = (1641076108123 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082E0LogPositive.hi = q11EdgeS004G029082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082E0AtanMagnitude : Rat := ((740467020763990406921 : Rat) / 354728662912500000000)
def q11EdgeS004G029082E0AtanReduced : Rat := ((354728662912500000000 : Rat) / 740467020763990406921)
def q11EdgeS004G029082E0AtanRatio : Rat := ((-31009694938990406921 : Rat) / 1835662704440480813842)
def q11EdgeS004G029082E0AtanDown : Rat := ((-4643489253 : Rat) / 274877906944)
def q11EdgeS004G029082E0AtanUp : Rat := ((-18573957011 : Rat) / 1099511627776)
def q11EdgeS004G029082E0AtanIndex : Nat := 2
theorem q11EdgeS004G029082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082E0AtanArgument = q11EdgeS004G029082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082E0AtanArgument = N3.frac (740467020763990406921) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (740467020763990406921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740467020763990406921 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082E0AtanMagnitude = N3.frac (740467020763990406921) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740467020763990406921 : Int) * 354728662912500000000 = (740467020763990406921 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082E0AtanArgument = q11EdgeS004G029082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082E0AtanMagnitude = q11EdgeS004G029082E0AtanReduced := by
  have hBridge1 : q11EdgeS004G029082E0AtanMagnitude = N3.frac (740467020763990406921) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (1 : Int) * 354728662912500000000 < (740467020763990406921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385738357851490406920 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 354728662912500000000 * (740467020763990406921 : Int) = (354728662912500000000 : Int) * 1 * (740467020763990406921 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082E0AtanMagnitude) = N3.frac (354728662912500000000) (740467020763990406921) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082E0AtanReduced = N3.frac (354728662912500000000) (740467020763990406921) := rfl
  have hInt14 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (354728662912500000000 : Int) * 740467020763990406921 = (354728662912500000000 : Int) * 740467020763990406921 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082E0AtanMagnitude) = q11EdgeS004G029082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082E0AtanIndex_exact : atIdx q11EdgeS004G029082E0AtanReduced = q11EdgeS004G029082E0AtanIndex := by
  have hBridge1 : q11EdgeS004G029082E0AtanReduced = N3.frac (354728662912500000000) (740467020763990406921) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (740467020763990406921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740467020763990406920 rfl
  have hInt12 : (1 : Int) * 740467020763990406921 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2097362282536009593079 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (740467020763990406921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740467020763990406920 rfl
  have hInt24 : (3 : Int) * 740467020763990406921 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 616428241008028779237 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082E0AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (740467020763990406921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 740467020763990406920 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (354728662912500000000 : Int) * 8 < (5 : Int) * 740467020763990406921 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 864505800519952034604 rfl
  have hBridge37 : q11EdgeS004G029082E0AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G029082E0AtanIndex]
theorem q11EdgeS004G029082E0AtanRatio_exact : (q11EdgeS004G029082E0AtanReduced - (q11EdgeS004G029082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082E0AtanReduced * ((q11EdgeS004G029082E0AtanIndex : Rat) / 4)) = q11EdgeS004G029082E0AtanRatio := by
  have hBridge1 : q11EdgeS004G029082E0AtanReduced = N3.frac (354728662912500000000) (740467020763990406921) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G029082E0AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G029082E0AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082E0AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1480934041527980813842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((354728662912500000000 : Int) * 2 - (1 : Int) * 740467020763990406921) * (1480934041527980813842 : Int) = (-31009694938990406921 : Int) * 740467020763990406921 * 2 := rfl
  have hBridge16 : (q11EdgeS004G029082E0AtanReduced - ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (-31009694938990406921) (1480934041527980813842) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354728662912500000000 : Int) * (1 : Int) * (740467020763990406921 : Int) = (177364331456250000000 : Int) * 740467020763990406921 * 2 := rfl
  have hBridge22 : (q11EdgeS004G029082E0AtanReduced * ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (177364331456250000000) (740467020763990406921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 740467020763990406921 + (177364331456250000000 : Int) * 1) * (740467020763990406921 : Int) = (917831352220240406921 : Int) * 1 * 740467020763990406921 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082E0AtanReduced * ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (917831352220240406921) (740467020763990406921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1480934041527980813842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (740467020763990406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1835662704440480813842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (917831352220240406921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-31009694938990406921 : Int) * 740467020763990406921 * (1835662704440480813842 : Int) = (-31009694938990406921 : Int) * 1480934041527980813842 * (917831352220240406921 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082E0AtanReduced - ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082E0AtanReduced * ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-31009694938990406921) (1835662704440480813842) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082E0AtanRatio = N3.frac (-31009694938990406921) (1835662704440480813842) := rfl
  have hInt35 : (1835662704440480813842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1835662704440480813842 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-31009694938990406921 : Int) * 1835662704440480813842 = (-31009694938990406921 : Int) * 1835662704440480813842 := rfl
  have hBridge38 : ((q11EdgeS004G029082E0AtanReduced - ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082E0AtanReduced * ((q11EdgeS004G029082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082E0AtanDown_exact : rdn q11EdgeS004G029082E0AtanRatio = q11EdgeS004G029082E0AtanDown := by
  have hBridge1 : q11EdgeS004G029082E0AtanRatio = N3.frac (-31009694938990406921) (1835662704440480813842) := rfl
  have hInt2 : 0 < (1835662704440480813842 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-18573957012 : Int) * 1835662704440480813842 ≤ (-31009694938990406921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1602620825154756322408 rfl
  have hInt4 : (-31009694938990406921 : Int) * 1099511627776 < ((-18573957012 : Int)+1) * 1835662704440480813842 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 233041879285724491433 rfl
  have hBridge5 : (rdn q11EdgeS004G029082E0AtanRatio) = N3.frac (-18573957012) 1099511627776 := root129_rdn_cert (-18573957012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18573957012 : Int) * 274877906944 = (-4643489253 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082E0AtanRatio) = q11EdgeS004G029082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082E0AtanUp_exact : rup q11EdgeS004G029082E0AtanRatio = q11EdgeS004G029082E0AtanUp := by
  have hBridge1 : q11EdgeS004G029082E0AtanRatio = N3.frac (-31009694938990406921) (1835662704440480813842) := rfl
  have hInt2 : 0 < (1835662704440480813842 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-18573957011 : Int)-1) * 1835662704440480813842 < (-31009694938990406921 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1602620825154756322407 rfl
  have hInt4 : (-31009694938990406921 : Int) * 1099511627776 ≤ (-18573957011 : Int) * 1835662704440480813842 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 233041879285724491434 rfl
  have hBridge5 : (rup q11EdgeS004G029082E0AtanRatio) = N3.frac (-18573957011) 1099511627776 := root129_rup_cert (-18573957011 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082E0AtanUp = N3.frac (-18573957011) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-18573957011 : Int) * 1099511627776 = (-18573957011 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082E0AtanRatio) = q11EdgeS004G029082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082E0AtanH0 : Rat := ((948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957 : Rat) / (385 * 2 ^ 380))
def q11EdgeS004G029082E0AtanH1 : Rat := ((12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601 : Rat) / (1155 * 2 ^ 304))
def q11EdgeS004G029082E0AtanH2 : Rat := ((33207885449418347980556327884201602071075479214138664109526043355629317 : Rat) / (385 * 2 ^ 228))
def q11EdgeS004G029082E0AtanH3 : Rat := ((62784963209868661724662743920932211012297542551 : Rat) / (77 * 2 ^ 152))
def q11EdgeS004G029082E0AtanH4 : Rat := ((830942443053073019128415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G029082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082E0AtanP1 : Rat := ((21561992442726498009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G029082E0AtanP2 : Rat := ((464919518100194612522899895313080964081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G029082E0AtanP3 : Rat := ((10024591135752441538192916943173656212099857227862647014729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G029082E0AtanP4 : Rat := ((216150158310517185930725726961030170355921497875794494730927033059888412174561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G029082E0AtanP5 : Rat := ((4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G029082E0AtanP6 : Rat := ((100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G029082E0AtanH6_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 6 0 = q11EdgeS004G029082E0AtanH6 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082E0AtanH5_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 5 1 = q11EdgeS004G029082E0AtanH5 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-21561992442726498009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH6)) = q11EdgeS004G029082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E0AtanDown ^ 2) 5 0 q11EdgeS004G029082E0AtanH6 q11EdgeS004G029082E0AtanH5 q11EdgeS004G029082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_826f6c168249629e : q11EdgeS004G029082E0AtanH4 = N3.frac (830942443053073019128415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanH4_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 4 2 = q11EdgeS004G029082E0AtanH4 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH4 = N3.frac (830942443053073019128415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_826f6c168249629e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21561992442726498009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-21561992442726498009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH5) = N3.frac (-21561992442726498009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-21561992442726498009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (830942443053073019128415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH5)) = N3.frac (830942443053073019128415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (830942443053073019128415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (830942443053073019128415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH5)) = q11EdgeS004G029082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E0AtanDown ^ 2) 4 1 q11EdgeS004G029082E0AtanH5 q11EdgeS004G029082E0AtanH4 q11EdgeS004G029082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_73bfc7ea0967a562 : q11EdgeS004G029082E0AtanH3 = N3.frac (62784963209868661724662743920932211012297542551) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanH3_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 3 3 = q11EdgeS004G029082E0AtanH3 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH3 = N3.frac (62784963209868661724662743920932211012297542551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_73bfc7ea0967a562
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E0AtanH4 = N3.frac (830942443053073019128415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_826f6c168249629e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-21561992442726498009 : Int) * (830942443053073019128415 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-1990752741939005985976962120796426934758415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH4) = N3.frac (-1990752741939005985976962120796426934758415) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-1990752741939005985976962120796426934758415 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62784963209868661724662743920932211012297542551 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH4)) = N3.frac (62784963209868661724662743920932211012297542551) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62784963209868661724662743920932211012297542551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62784963209868661724662743920932211012297542551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH4)) = q11EdgeS004G029082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E0AtanDown ^ 2) 3 2 q11EdgeS004G029082E0AtanH4 q11EdgeS004G029082E0AtanH3 q11EdgeS004G029082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_7549ed37f43ca99c : q11EdgeS004G029082E0AtanH2 = N3.frac (33207885449418347980556327884201602071075479214138664109526043355629317) (((385 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanH2_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 2 4 = q11EdgeS004G029082E0AtanH2 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH2 = N3.frac (33207885449418347980556327884201602071075479214138664109526043355629317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7549ed37f43ca99c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E0AtanH3 = N3.frac (62784963209868661724662743920932211012297542551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_73bfc7ea0967a562
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-21561992442726498009 : Int) * (62784963209868661724662743920932211012297542551 : Int) * (((77 * 2 ^ 228 : Nat) : Int) : Int) = (-1353768902248049294686940601316583769096542886264237438720894280959 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH3) = N3.frac (-1353768902248049294686940601316583769096542886264237438720894280959) (((77 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 228 : Nat) : Int) + (-1353768902248049294686940601316583769096542886264237438720894280959 : Int) * 5) * (((385 * 2 ^ 228 : Nat) : Int) : Int) = (33207885449418347980556327884201602071075479214138664109526043355629317 : Int) * 5 * ((77 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH3)) = N3.frac (33207885449418347980556327884201602071075479214138664109526043355629317) (((385 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (33207885449418347980556327884201602071075479214138664109526043355629317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) = (33207885449418347980556327884201602071075479214138664109526043355629317 : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH3)) = q11EdgeS004G029082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E0AtanDown ^ 2) 2 3 q11EdgeS004G029082E0AtanH3 q11EdgeS004G029082E0AtanH2 q11EdgeS004G029082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2f99987a943145da : q11EdgeS004G029082E0AtanH1 = N3.frac (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601) (((1155 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanH1_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 1 5 = q11EdgeS004G029082E0AtanH1 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH1 = N3.frac (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2f99987a943145da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E0AtanH2 = N3.frac (33207885449418347980556327884201602071075479214138664109526043355629317) (((385 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7549ed37f43ca99c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21561992442726498009 : Int) * (33207885449418347980556327884201602071075479214138664109526043355629317 : Int) * (((385 * 2 ^ 304 : Nat) : Int) : Int) = (-716028175099285655114984004810372137981044676086032587207369831161734079739134491742529853 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((385 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH2) = N3.frac (-716028175099285655114984004810372137981044676086032587207369831161734079739134491742529853) (((385 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 304 : Nat) : Int) + (-716028175099285655114984004810372137981044676086032587207369831161734079739134491742529853 : Int) * 3) * (((1155 * 2 ^ 304 : Nat) : Int) : Int) = (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601 : Int) * 3 * ((385 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH2)) = N3.frac (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601) (((1155 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) = (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601 : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH2)) = q11EdgeS004G029082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E0AtanDown ^ 2) 1 4 q11EdgeS004G029082E0AtanH2 q11EdgeS004G029082E0AtanH1 q11EdgeS004G029082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8a885243322a782a : q11EdgeS004G029082E0AtanH0 = N3.frac (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957) (((385 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanH0_exact : hsum (-q11EdgeS004G029082E0AtanDown ^ 2) 0 6 = q11EdgeS004G029082E0AtanH0 := by
  have hBridge1 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge8 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (-21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082E0AtanH0 = N3.frac (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8a885243322a782a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082E0AtanH1 = N3.frac (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601) (((1155 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_2f99987a943145da
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-21561992442726498009 : Int) * (12545993529695136434448280488587338355663102170953909206157003058529503604302936706614500246601 : Int) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (-90172205891260691227994350443808763890045588482126853278491037494141291204473424927570211025008783249775878505803 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1155 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH1) = N3.frac (-90172205891260691227994350443808763890045588482126853278491037494141291204473424927570211025008783249775878505803) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 380 : Nat) : Int) + (-90172205891260691227994350443808763890045588482126853278491037494141291204473424927570211025008783249775878505803 : Int) * 1) * (((385 * 2 ^ 380 : Nat) : Int) : Int) = (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957 : Int) * 1 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH1)) = N3.frac (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957) (((385 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) = (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957 : Int) * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082E0AtanDown ^ 2)) * q11EdgeS004G029082E0AtanH1)) = q11EdgeS004G029082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082E0AtanDown ^ 2) 0 5 q11EdgeS004G029082E0AtanH1 q11EdgeS004G029082E0AtanH0 q11EdgeS004G029082E0AtanH1_exact hBridge33
theorem q11EdgeS004G029082E0AtanP0_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082E0AtanP0 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_58466b6947b694d0 : q11EdgeS004G029082E0AtanP1 = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanP1_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082E0AtanP1 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP1 = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_58466b6947b694d0
  have hBridge2 : q11EdgeS004G029082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge10 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (21561992442726498009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0AtanP0 * (q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (21561992442726498009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (21561992442726498009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E0AtanP0 * (q11EdgeS004G029082E0AtanDown ^ 2)) = q11EdgeS004G029082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0AtanDown ^ 2) 0 q11EdgeS004G029082E0AtanP0 q11EdgeS004G029082E0AtanP1 q11EdgeS004G029082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4862452da46bff27 : q11EdgeS004G029082E0AtanP2 = N3.frac (464919518100194612522899895313080964081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanP2_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082E0AtanP2 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP2 = N3.frac (464919518100194612522899895313080964081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4862452da46bff27
  have hBridge2 : q11EdgeS004G029082E0AtanP1 = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_58466b6947b694d0
  have hBridge3 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge10 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (21561992442726498009 : Int) * (21561992442726498009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (464919518100194612522899895313080964081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0AtanP1 * (q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (464919518100194612522899895313080964081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (464919518100194612522899895313080964081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (464919518100194612522899895313080964081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E0AtanP1 * (q11EdgeS004G029082E0AtanDown ^ 2)) = q11EdgeS004G029082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0AtanDown ^ 2) 1 q11EdgeS004G029082E0AtanP1 q11EdgeS004G029082E0AtanP2 q11EdgeS004G029082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_30cafd8dc3050ea1 : q11EdgeS004G029082E0AtanP3 = N3.frac (10024591135752441538192916943173656212099857227862647014729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanP3_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082E0AtanP3 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP3 = N3.frac (10024591135752441538192916943173656212099857227862647014729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_30cafd8dc3050ea1
  have hBridge2 : q11EdgeS004G029082E0AtanP2 = N3.frac (464919518100194612522899895313080964081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4862452da46bff27
  have hBridge3 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge10 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (464919518100194612522899895313080964081 : Int) * (21561992442726498009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (10024591135752441538192916943173656212099857227862647014729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0AtanP2 * (q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (10024591135752441538192916943173656212099857227862647014729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10024591135752441538192916943173656212099857227862647014729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (10024591135752441538192916943173656212099857227862647014729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E0AtanP2 * (q11EdgeS004G029082E0AtanDown ^ 2)) = q11EdgeS004G029082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0AtanDown ^ 2) 2 q11EdgeS004G029082E0AtanP2 q11EdgeS004G029082E0AtanP3 q11EdgeS004G029082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bdca14cea25e82ae : q11EdgeS004G029082E0AtanP4 = N3.frac (216150158310517185930725726961030170355921497875794494730927033059888412174561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanP4_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082E0AtanP4 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP4 = N3.frac (216150158310517185930725726961030170355921497875794494730927033059888412174561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bdca14cea25e82ae
  have hBridge2 : q11EdgeS004G029082E0AtanP3 = N3.frac (10024591135752441538192916943173656212099857227862647014729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_30cafd8dc3050ea1
  have hBridge3 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge10 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10024591135752441538192916943173656212099857227862647014729 : Int) * (21561992442726498009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (216150158310517185930725726961030170355921497875794494730927033059888412174561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0AtanP3 * (q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (216150158310517185930725726961030170355921497875794494730927033059888412174561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (216150158310517185930725726961030170355921497875794494730927033059888412174561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (216150158310517185930725726961030170355921497875794494730927033059888412174561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E0AtanP3 * (q11EdgeS004G029082E0AtanDown ^ 2)) = q11EdgeS004G029082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0AtanDown ^ 2) 3 q11EdgeS004G029082E0AtanP3 q11EdgeS004G029082E0AtanP4 q11EdgeS004G029082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_dfa8e8b4ef08e98e : q11EdgeS004G029082E0AtanP5 = N3.frac (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanP5_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082E0AtanP5 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP5 = N3.frac (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dfa8e8b4ef08e98e
  have hBridge2 : q11EdgeS004G029082E0AtanP4 = N3.frac (216150158310517185930725726961030170355921497875794494730927033059888412174561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_bdca14cea25e82ae
  have hBridge3 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge10 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (216150158310517185930725726961030170355921497875794494730927033059888412174561 : Int) * (21561992442726498009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0AtanP4 * (q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E0AtanP4 * (q11EdgeS004G029082E0AtanDown ^ 2)) = q11EdgeS004G029082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0AtanDown ^ 2) 4 q11EdgeS004G029082E0AtanP4 q11EdgeS004G029082E0AtanP5 q11EdgeS004G029082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_336e4062582700e9 : q11EdgeS004G029082E0AtanP6 = N3.frac (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanP6_exact : (q11EdgeS004G029082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082E0AtanP6 := by
  have hBridge1 : q11EdgeS004G029082E0AtanP6 = N3.frac (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_336e4062582700e9
  have hBridge2 : q11EdgeS004G029082E0AtanP5 = N3.frac (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_dfa8e8b4ef08e98e
  have hBridge3 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-4643489253 : Int) * (-4643489253 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (21561992442726498009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082E0AtanDown ^ 2) = (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanDown) := pow_two q11EdgeS004G029082E0AtanDown
  have hBridge10 : (q11EdgeS004G029082E0AtanDown ^ 2) = N3.frac (21561992442726498009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4660628079985507711807042399647643214310617826495707739700519940205977556913551175874951926949049 : Int) * (21561992442726498009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082E0AtanP5 * (q11EdgeS004G029082E0AtanDown ^ 2)) = N3.frac (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082E0AtanP5 * (q11EdgeS004G029082E0AtanDown ^ 2)) = q11EdgeS004G029082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082E0AtanDown ^ 2) 5 q11EdgeS004G029082E0AtanP5 q11EdgeS004G029082E0AtanP6 q11EdgeS004G029082E0AtanP5_exact hBridge19
def q11EdgeS004G029082E0AtanSeries : QI := ⟨((-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041 : Rat) / (385 * 2 ^ 494)), ((-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031 : Rat) / (385 * 2 ^ 494))⟩
def q11EdgeS004G029082E0AtanShifted : QI := ⟨((838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751 : Rat) / (36716461181640625 * 2 ^ 494)), ((167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837 : Rat) / (7343292236328125 * 2 ^ 494))⟩
def q11EdgeS004G029082E0AtanPositive : QI := ⟨((422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827 : Rat) / (7343292236328125 * 2 ^ 494)), ((2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489 : Rat) / (36716461181640625 * 2 ^ 494))⟩
def q11EdgeS004G029082E0AtanValue : QI := ⟨((154486884923 : Rat) / 137438953472), ((617947539693 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3437b907d3f34382 : q11EdgeS004G029082E0AtanSeries.lo = N3.frac (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_338ccbe26a567dda : q11EdgeS004G029082E0AtanSeries.hi = N3.frac (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031) (((385 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanSeries_exact : atser q11EdgeS004G029082E0AtanRatio = q11EdgeS004G029082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082E0AtanRatio q11EdgeS004G029082E0AtanDown q11EdgeS004G029082E0AtanUp q11EdgeS004G029082E0AtanH0 q11EdgeS004G029082E0AtanP6 q11EdgeS004G029082E0AtanSeries
    q11EdgeS004G029082E0AtanDown_exact q11EdgeS004G029082E0AtanUp_exact q11EdgeS004G029082E0AtanH0_exact q11EdgeS004G029082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E0AtanDown = N3.frac (-4643489253) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G029082E0AtanUp = N3.frac (-18573957011) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082E0AtanH0 = N3.frac (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957) (((385 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_8a885243322a782a
  have hBridge7 : q11EdgeS004G029082E0AtanP6 = N3.frac (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_336e4062582700e9
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-4643489253 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4643489252 rfl
  have hBridge11 : q11EdgeS004G029082E0AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (-4643489253 : Int) * (948020601894850895354236408059261898420841180607092683594227319002168538835447156912228211547143273823659710138251957 : Int) * (((385 * 2 ^ 418 : Nat) : Int) : Int) = (-4402123476521331568614824388844505212429553693368866891844723968625572293777112008571336364602570294851400081156068106535718121 : Int) * 274877906944 * ((385 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanH0) = N3.frac (-4402123476521331568614824388844505212429553693368866891844723968625572293777112008571336364602570294851400081156068106535718121) (((385 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082E0AtanDown) = N3.frac (4643489253) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-4643489253) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (4643489253 : Int) * (100492427439006425772315126485057988545600722911989941787372553414129897998216057046592305300381492064986855542943441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (466635506820908651071687514762702434893294057270856159533760062885680639700702474067886289934816395203871241299921348270339573 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) = N3.frac (466635506820908651071687514762702434893294057270856159533760062885680639700702474067886289934816395203871241299921348270339573) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (466635506820908651071687514762702434893294057270856159533760062885680639700702474067886289934816395203871241299921348270339573 : Int) * 1 * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (35895038986223742390129808827900187299484158251604319964135389452744664592361728774452791533447415015682403176917026790026121 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) / (13 : Rat)) = N3.frac (35895038986223742390129808827900187299484158251604319964135389452744664592361728774452791533447415015682403176917026790026121) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt33 : ((-4402123476521331568614824388844505212429553693368866891844723968625572293777112008571336364602570294851400081156068106535718121 : Int) * ((1 * 2 ^ 494 : Nat) : Int) - (35895038986223742390129808827900187299484158251604319964135389452744664592361728774452791533447415015682403176917026790026121 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanH0) - (((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) / (13 : Rat))) = N3.frac (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((385 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt36 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt38 : ((-4402123476521331568614824388844505212429553693368866891844723968625572293777112008571336364602570294851400081156068106535718121 : Int) * ((1 * 2 ^ 494 : Nat) : Int) + (35895038986223742390129808827900187299484158251604319964135389452744664592361728774452791533447415015682403176917026790026121 : Int) * ((385 * 2 ^ 418 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-332615045743646972305437407496165279337608703731811302738013185387730836393556366992965797589486449660985146526466076974902817981109766970187673306871 : Int) * ((385 * 2 ^ 418 : Nat) : Int) * ((1 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanH0) + (((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) / (13 : Rat))) = N3.frac (-332615045743646972305437407496165279337608703731811302738013185387730836393556366992965797589486449660985146526466076974902817981109766970187673306871) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-18573957011 : Int) * 274877906944 - (-4643489253 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G029082E0AtanUp - q11EdgeS004G029082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt48 : ((-332615045743646972305437407496165279337608703731811302738013185387730836393556366992965797589486449660985146526466076974902817981109766970187673306871 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 494 : Nat) : Int)) * (((385 * 2 ^ 494 : Nat) : Int) : Int) = (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031 : Int) * ((385 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanH0) + (((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G029082E0AtanUp - q11EdgeS004G029082E0AtanDown)) = N3.frac (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031) (((385 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082E0AtanSeries.lo = N3.frac (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3437b907d3f34382
  have hBridge53 : q11EdgeS004G029082E0AtanSeries.hi = N3.frac (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_338ccbe26a567dda
  have hInt54 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt56 : (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanH0) - (((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) / (13 : Rat))) = q11EdgeS004G029082E0AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt60 : (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031 : Int) * ((385 * 2 ^ 494 : Nat) : Int) = (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031 : Int) * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082E0AtanDown * q11EdgeS004G029082E0AtanH0) + (((-q11EdgeS004G029082E0AtanDown) * q11EdgeS004G029082E0AtanP6) / (13 : Rat))) + (q11EdgeS004G029082E0AtanUp - q11EdgeS004G029082E0AtanDown)) = q11EdgeS004G029082E0AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_73c064ac1b023154 : q11EdgeS004G029082E0AtanShifted.lo = N3.frac (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2f2ae02970688377 : q11EdgeS004G029082E0AtanShifted.hi = N3.frac (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanShifted_exact : atanS q11EdgeS004G029082E0AtanReduced = q11EdgeS004G029082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082E0AtanReduced q11EdgeS004G029082E0AtanRatio q11EdgeS004G029082E0AtanIndex q11EdgeS004G029082E0AtanSeries q11EdgeS004G029082E0AtanShifted
    q11EdgeS004G029082E0AtanIndex_exact q11EdgeS004G029082E0AtanRatio_exact q11EdgeS004G029082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082E0AtanSeries.lo = N3.frac (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3437b907d3f34382
  have hBridge9 : q11EdgeS004G029082E0AtanSeries.hi = N3.frac (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031) (((385 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_338ccbe26a567dda
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((463647609000806116214 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-332615045743646972305465046676184671619249103684608785882233788189584571719928751242844410981222568192141475175946831484464893431555993080815993420041 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G029082E0AtanSeries.lo) = N3.frac (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((385 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt18 : ((463647609000806116215 : Int) * ((385 * 2 ^ 494 : Nat) : Int) + (-332615045725737666138793653713029940711248272005337579610677668382394917885745414933851672758729102171398012271048888442524419356827474386058608183031 : Int) * 1000000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837 : Int) * 1000000000000000000000 * ((385 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G029082E0AtanSeries.hi) = N3.frac (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082E0AtanShifted.lo = N3.frac (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73c064ac1b023154
  have hBridge21 : q11EdgeS004G029082E0AtanShifted.hi = N3.frac (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f2ae02970688377
  have hInt22 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G029082E0AtanSeries.lo) = q11EdgeS004G029082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt27 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt28 : (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G029082E0AtanSeries.hi) = q11EdgeS004G029082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4106cb56a84aa06e : q11EdgeS004G029082E0AtanPositive.lo = N3.frac (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9e7a74b6f2bedc86 : q11EdgeS004G029082E0AtanPositive.hi = N3.frac (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082E0AtanPositive_exact : atanP q11EdgeS004G029082E0AtanMagnitude = q11EdgeS004G029082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082E0AtanMagnitude q11EdgeS004G029082E0AtanReduced q11EdgeS004G029082E0AtanShifted q11EdgeS004G029082E0AtanPositive
    q11EdgeS004G029082E0AtanReduced_exact q11EdgeS004G029082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E0AtanMagnitude = N3.frac (740467020763990406921) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (1 : Int) * 354728662912500000000 < (740467020763990406921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385738357851490406920 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082E0AtanShifted.lo = N3.frac (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_73c064ac1b023154
  have hBridge24 : q11EdgeS004G029082E0AtanShifted.hi = N3.frac (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_2f2ae02970688377
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt32 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) - (167795131389527988593115965036870884639302038312825064563291336234230497079837145239434873793081607280004082942367227898657957004463560011185412504115410830021324837 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) = (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827 : Int) * 100000000000000000000 * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082E0AtanShifted.hi) = N3.frac (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) - (838975656945931978432120840490943553660606363329524327521732278064900056823820777834328371813891089951697819634889312535844518605393001829864077310547562552207527751 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) = (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082E0AtanShifted.lo) = N3.frac (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082E0AtanPositive.lo = N3.frac (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4106cb56a84aa06e
  have hBridge46 : q11EdgeS004G029082E0AtanPositive.hi = N3.frac (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e7a74b6f2bedc86
  have hInt47 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) = (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082E0AtanShifted.hi) = q11EdgeS004G029082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) = (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082E0AtanShifted.lo) = q11EdgeS004G029082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082E0AtanValue_exact : atanI q11EdgeS004G029082E0AtanArgument = q11EdgeS004G029082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082E0AtanArgument q11EdgeS004G029082E0AtanMagnitude q11EdgeS004G029082E0AtanPositive q11EdgeS004G029082E0AtanValue
    q11EdgeS004G029082E0AtanMagnitude_exact q11EdgeS004G029082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E0AtanArgument = N3.frac (740467020763990406921) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (740467020763990406921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740467020763990406921 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082E0AtanPositive.lo = N3.frac (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827) (((7343292236328125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4106cb56a84aa06e
  have hBridge10 : q11EdgeS004G029082E0AtanPositive.hi = N3.frac (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489) (((36716461181640625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9e7a74b6f2bedc86
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1235895079384 : Int) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) ≤ (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 363647952196754058240648891282694118352540223575629190330355542640708991756551790139831212420433475259293018665974919136315408541728036631761614692097682911371722752 rfl
  have hInt13 : (422172992068364770894374623437234642031369714417465197491081270050179446580892358101994531635830465622217801183915251477458137815539972318171761508754821030281252827 : Int) * 1099511627776 < ((1235895079384 : Int)+1) * ((7343292236328125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11937420263138757097449525426796202807837990463750151257386779064218545570201261030893115604392902520873658984569315180793176032186335194151422107902317088628277247 rfl
  have hBridge14 : (rdn q11EdgeS004G029082E0AtanPositive.lo) = N3.frac (1235895079384) 1099511627776 := root129_rdn_cert (1235895079384 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((36716461181640625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt16 : ((1235895079386 : Int)-1) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) < (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1818239773375482996553005604531206092195360308212506250234807431578740651501740606072422691159677074798477024577320315398600352715328909975781296090993106238480318463 rfl
  have hInt17 : (2110864960343531819014721736191081400076204860739664240779140208708134145019520296915441843763838100838679709197143743789240122435888265674849507368151456044953186489 : Int) * 1099511627776 ≤ (1235895079386 : Int) * ((36716461181640625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 59687088923981080137486479016245513606530761984390457703904176945897035132024649781198948964454814102356363675400856186942570154242949153783887909006893761519681536 rfl
  have hBridge18 : (rup q11EdgeS004G029082E0AtanPositive.hi) = N3.frac (1235895079386) 1099511627776 := root129_rup_cert (1235895079386 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082E0AtanValue.lo = N3.frac (154486884923) (137438953472) := rfl
  have hBridge20 : q11EdgeS004G029082E0AtanValue.hi = N3.frac (617947539693) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1235895079384 : Int) * 137438953472 = (154486884923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082E0AtanPositive.lo) = q11EdgeS004G029082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1235895079386 : Int) * 549755813888 = (617947539693 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082E0AtanPositive.hi) = q11EdgeS004G029082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082E0 : EV := ⟨⟨((595546154093 : Rat) / 1099511627776), ((595546154097 : Rat) / 1099511627776)⟩, ⟨((820538054061 : Rat) / 1099511627776), ((1641076108123 : Rat) / 2199023255552)⟩, ⟨((154486884923 : Rat) / 137438953472), ((617947539693 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS004G029082E0AtU_exact : edge q11EdgeS004G029082E0U q11EdgeS004G029082Y = q11EdgeS004G029082E0 := by
  refine q11Edge082_exact q11EdgeS004G029082E0U q11EdgeS004G029082Y q11EdgeS004G029082E0LogArgument q11EdgeS004G029082E0AtanArgument q11EdgeS004G029082E0LogValue q11EdgeS004G029082E0AtanValue q11EdgeS004G029082E0
    q11EdgeS004G029082E0LogArgument_exact q11EdgeS004G029082E0AtanArgument_exact q11EdgeS004G029082E0LogValue_exact q11EdgeS004G029082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082E0U = N3.frac (740467020763990406921) (389284149374231645000) := rfl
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
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (740467020763990406921 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 740467020763990406921 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082E0LogValue.lo = N3.frac (820538054061) (549755813888) := rfl
  have hBridge25 : q11EdgeS004G029082E0LogValue.hi = N3.frac (1641076108123) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (820538054061 : Int) * (1099511627776 : Int) = (820538054061 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) = N3.frac (820538054061) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1641076108123 : Int) * (2199023255552 : Int) = (1641076108123 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) = N3.frac (1641076108123) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082E0AtanValue.lo = N3.frac (154486884923) (137438953472) := rfl
  have hBridge37 : q11EdgeS004G029082E0AtanValue.hi = N3.frac (617947539693) (549755813888) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((820538054061 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-278973573715 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) - (1 : Rat)) = N3.frac (-278973573715) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (85604489749171393556648034304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (740467020763990406921 : Int) * (-278973573715 : Int) * (85604489749171393556648034304000 : Int) = (-41314146200125902680545687936303 : Int) * 389284149374231645000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) - (1 : Rat))) = N3.frac (-41314146200125902680545687936303) (85604489749171393556648034304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (334392538082700756080656384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (154486884923 : Int) * (334392538082700756080656384 : Int) = (342505788289081534488984375 : Int) * 77856829874846329 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.lo) = N3.frac (342505788289081534488984375) (334392538082700756080656384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (85604489749171393556648034304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (334392538082700756080656384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (85604489749171393556648034304000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-41314146200125902680545687936303 : Int) * 334392538082700756080656384 + (342505788289081534488984375 : Int) * 85604489749171393556648034304000) * (85604489749171393556648034304000 : Int) = (46367335601878970148634312063697 : Int) * 85604489749171393556648034304000 * 334392538082700756080656384 := rfl
  have hBridge57 : ((q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.lo)) = N3.frac (46367335601878970148634312063697) (85604489749171393556648034304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1641076108123 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-557947147429 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) - (1 : Rat)) = N3.frac (-557947147429) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (740467020763990406921 : Int) * (-557947147429 : Int) * (856044897491713935566480343040000 : Int) = (-413141462000518559784692888956109 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) - (1 : Rat))) = N3.frac (-413141462000518559784692888956109) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (617947539693 : Int) * (1337570152330803024322625536 : Int) = (1370023153158543192099140625 : Int) * 77856829874846329 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.hi) = N3.frac (1370023153158543192099140625) (1337570152330803024322625536) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1337570152330803024322625536 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-413141462000518559784692888956109 : Int) * 1337570152330803024322625536 + (1370023153158543192099140625 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (463673356020949083158757111043891 : Int) * 856044897491713935566480343040000 * 1337570152330803024322625536 := rfl
  have hBridge77 : ((q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.hi)) = N3.frac (463673356020949083158757111043891) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (85604489749171393556648034304000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (595546154093 : Int) * 85604489749171393556648034304000 ≤ (46367335601878970148634312063697 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 45357486112367558345908260175872 rfl
  have hInt80 : (46367335601878970148634312063697 : Int) * 1099511627776 < ((595546154093 : Int)+1) * 85604489749171393556648034304000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40247003636803835210739774128127 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.lo))) = N3.frac (595546154093) 1099511627776 := root129_rdn_cert (595546154093 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((595546154097 : Int)-1) * 856044897491713935566480343040000 < (463673356020949083158757111043891 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 259705426274101564428998898876415 rfl
  have hInt84 : (463673356020949083158757111043891 : Int) * 1099511627776 ≤ (595546154097 : Int) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 596339471217612371137481444163584 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.hi))) = N3.frac (595546154097) 1099511627776 := root129_rup_cert (595546154097 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082E0.g.lo = N3.frac (595546154093) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (595546154093 : Int) * 1099511627776 = (595546154093 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.lo))) = q11EdgeS004G029082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082E0.g.hi = N3.frac (595546154097) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (595546154097 : Int) * 1099511627776 = (595546154097 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082E0AtanValue.hi))) = q11EdgeS004G029082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082E0.l.lo = N3.frac (820538054061) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (820538054061 : Int) * 1099511627776 = (820538054061 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.lo) = q11EdgeS004G029082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082E0.l.hi = N3.frac (1641076108123) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1641076108123 : Int) * 2199023255552 = (1641076108123 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082E0LogValue.hi) = q11EdgeS004G029082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082E0.a.lo = N3.frac (154486884923) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (154486884923 : Int) * 137438953472 = (154486884923 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS004G029082E0AtanValue.lo = q11EdgeS004G029082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082E0.a.hi = N3.frac (617947539693) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (617947539693 : Int) * 549755813888 = (617947539693 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS004G029082E0AtanValue.hi = q11EdgeS004G029082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082E0_exact : edge (q11EdgeS004G029082X) q11EdgeS004G029082Y = q11EdgeS004G029082E0 := by
  rw [q11EdgeS004G029082E0U_exact]
  exact q11EdgeS004G029082E0AtU_exact

end Li2Lean.P0.Q11Data
end
