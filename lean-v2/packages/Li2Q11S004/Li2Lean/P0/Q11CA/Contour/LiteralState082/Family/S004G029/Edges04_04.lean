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
def q11EdgeS004G029082P04U : Rat := ((448503908733316673171 : Rat) / 389284149374231645000)
def q11EdgeS004G029082P04LogArgument : Rat := ((326988180440753304957914097686583231195241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082P04AtanArgument : Rat := ((448503908733316673171 : Rat) / 354728662912500000000)
theorem q11EdgeS004G029082P04U_exact : q11EdgeS004G029082X - pinnedEdge 4 = q11EdgeS004G029082P04U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 32 - (24 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (448503908733316673171 : Int) * 389284149374231645000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G029082X - pinnedEdge 4) = N3.frac (448503908733316673171) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082P04U = N3.frac (448503908733316673171) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (448503908733316673171 : Int) * 389284149374231645000 = (448503908733316673171 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X - pinnedEdge 4) = q11EdgeS004G029082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082P04LogArgument_exact : q11EdgeS004G029082P04U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082P04LogArgument := by
  have hBridge1 : q11EdgeS004G029082P04U = N3.frac (448503908733316673171) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (448503908733316673171 : Int) * (448503908733316673171 : Int) * (151542148954019096045439534119406025000000 : Int) = (201155756149063251975257847686583231195241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082P04U * q11EdgeS004G029082P04U) = N3.frac (201155756149063251975257847686583231195241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04U ^ 2) = (q11EdgeS004G029082P04U * q11EdgeS004G029082P04U) := pow_two q11EdgeS004G029082P04U
  have hBridge8 : (q11EdgeS004G029082P04U ^ 2) = N3.frac (201155756149063251975257847686583231195241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((201155756149063251975257847686583231195241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (326988180440753304957914097686583231195241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082P04U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (326988180440753304957914097686583231195241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082P04LogArgument = N3.frac (326988180440753304957914097686583231195241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (326988180440753304957914097686583231195241 : Int) * 151542148954019096045439534119406025000000 = (326988180440753304957914097686583231195241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082P04U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082P04AtanArgument_exact : q11EdgeS004G029082P04U / q11EdgeS004G029082Y = q11EdgeS004G029082P04AtanArgument := by
  have hBridge1 : q11EdgeS004G029082P04U = N3.frac (448503908733316673171) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (448503908733316673171 : Int) * 77856829874846329 * (354728662912500000000 : Int) = (448503908733316673171 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082P04U / q11EdgeS004G029082Y) = N3.frac (448503908733316673171) (354728662912500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082P04AtanArgument = N3.frac (448503908733316673171) (354728662912500000000) := rfl
  have hInt10 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (448503908733316673171 : Int) * 354728662912500000000 = (448503908733316673171 : Int) * 354728662912500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082P04U / q11EdgeS004G029082Y) = q11EdgeS004G029082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082P04LogK : Int := 1
def q11EdgeS004G029082P04LogDown : Rat := ((593114372835 : Rat) / 549755813888)
def q11EdgeS004G029082P04LogUp : Rat := ((1186228745671 : Rat) / 1099511627776)
def q11EdgeS004G029082P04LogY : Rat := ((43358558947 : Rat) / 1142870186723)
theorem q11EdgeS004G029082P04LogK_exact : logRed q11EdgeS004G029082P04LogArgument = q11EdgeS004G029082P04LogK := by
  have hBridge1 : q11EdgeS004G029082P04LogArgument = N3.frac (326988180440753304957914097686583231195241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (60789105001863440606784317065065893998361 : Int) * 326988180440753304957914097686583231195241 + (-131166932581986785185566557799183062369941 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082P04LogArgument.num = (326988180440753304957914097686583231195241 : Int) ∧ q11EdgeS004G029082P04LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (60789105001863440606784317065065893998361) (-131166932581986785185566557799183062369941) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 326988180440753304957914097686583231195241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (326988180440753304957914097686583231195241 : Nat) < 2 ^ (137 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 326988180440753304957914097686583231195241 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 151542148954019096045439534119406025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (151542148954019096045439534119406025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 151542148954019096045439534119406025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (326988180440753304957914097686583231195241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (326988180440753304957914097686583231195241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082P04LogArgument / pow2z (1 : Int)) = N3.frac (326988180440753304957914097686583231195241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (303084297908038192090879068238812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303084297908038192090879068238812049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (326988180440753304957914097686583231195241 : Int) * 3 ≤ (4 : Int) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231372650309892853489773979895498506414277 rfl
  have hBridge42 : (q11EdgeS004G029082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (303084297908038192090879068238812050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 303084297908038192090879068238812049999999 rfl
  have hInt45 : (2 : Int) * 303084297908038192090879068238812050000000 ≤ (326988180440753304957914097686583231195241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 374795945506183530691984156582125593585723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G029082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 326988180440753304957914097686583231195241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082P04LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS004G029082P04LogDown_exact : rdn (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK) = q11EdgeS004G029082P04LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogArgument = N3.frac (326988180440753304957914097686583231195241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (326988180440753304957914097686583231195241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (326988180440753304957914097686583231195241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK) = N3.frac (326988180440753304957914097686583231195241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (303084297908038192090879068238812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1186228745670 : Int) * 303084297908038192090879068238812050000000 ≤ (326988180440753304957914097686583231195241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 200321847509868956369050324803850474614016 rfl
  have hInt18 : (326988180440753304957914097686583231195241 : Int) * 1099511627776 < ((1186228745670 : Int)+1) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 102762450398169235721828743434961575385983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK)) = N3.frac (1186228745670) 1099511627776 := root129_rdn_cert (1186228745670 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P04LogDown = N3.frac (593114372835) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186228745670 : Int) * 549755813888 = (593114372835 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK)) = q11EdgeS004G029082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P04LogUp_exact : rup (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK) = q11EdgeS004G029082P04LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082P04LogK = pow2z (1 : Int) := by simp only [q11EdgeS004G029082P04LogK]
  have hBridge8 : pow2z q11EdgeS004G029082P04LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogArgument = N3.frac (326988180440753304957914097686583231195241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (303084297908038192090879068238812050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (326988180440753304957914097686583231195241 : Int) * 1 * (303084297908038192090879068238812050000000 : Int) = (326988180440753304957914097686583231195241 : Int) * 151542148954019096045439534119406025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK) = N3.frac (326988180440753304957914097686583231195241) (303084297908038192090879068238812050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (303084297908038192090879068238812050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1186228745671 : Int)-1) * 303084297908038192090879068238812050000000 < (326988180440753304957914097686583231195241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200321847509868956369050324803850474614015 rfl
  have hInt18 : (326988180440753304957914097686583231195241 : Int) * 1099511627776 ≤ (1186228745671 : Int) * 303084297908038192090879068238812050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 102762450398169235721828743434961575385984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK)) = N3.frac (1186228745671) 1099511627776 := root129_rup_cert (1186228745671 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082P04LogUp = N3.frac (1186228745671) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1186228745671 : Int) * 1099511627776 = (1186228745671 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082P04LogArgument / pow2z q11EdgeS004G029082P04LogK)) = q11EdgeS004G029082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082P04LogY_exact : logCoordinate q11EdgeS004G029082P04LogDown = q11EdgeS004G029082P04LogY := by
  have hBridge1 : q11EdgeS004G029082P04LogDown = N3.frac (593114372835) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((593114372835 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (43358558947 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082P04LogDown - (1 : Rat)) = N3.frac (43358558947) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((593114372835 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1142870186723 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082P04LogDown + (1 : Rat)) = N3.frac (1142870186723) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43358558947 : Int) * 549755813888 * (1142870186723 : Int) = (43358558947 : Int) * 549755813888 * (1142870186723 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082P04LogDown - (1 : Rat)) / (q11EdgeS004G029082P04LogDown + (1 : Rat))) = N3.frac (43358558947) (1142870186723) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082P04LogDown = ((q11EdgeS004G029082P04LogDown - (1 : Rat)) / (q11EdgeS004G029082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082P04LogDown = N3.frac (43358558947) (1142870186723) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt23 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (43358558947 : Int) * 1142870186723 = (43358558947 : Int) * 1142870186723 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082P04LogDown = q11EdgeS004G029082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082P04LogH0 : Rat := ((1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652 : Rat) / 1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435)
def q11EdgeS004G029082P04LogH1 : Rat := ((305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313 : Rat) / 916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515)
def q11EdgeS004G029082P04LogH2 : Rat := ((140529898549084996829387643920658766395213284890020658110238794665421722912 : Rat) / 701927045248387002363894844101434461948332989083232211653169747203596564035)
def q11EdgeS004G029082P04LogH3 : Rat := ((15371512505871346932065578844043899387105124263869 : Rat) / 107480125366067556851195560255505460813965221692783)
def q11EdgeS004G029082P04LogH4 : Rat := ((1307690416582596182182300 : Rat) / 11755370373302383969308561)
def q11EdgeS004G029082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P04LogP1 : Rat := ((1879964633960473748809 : Rat) / 1306152263700264885478729)
def q11EdgeS004G029082P04LogP2 : Rat := ((3534267024942138047294201566345214028918481 : Rat) / 1706033735969326299225326353261991441491511455441)
def q11EdgeS004G029082P04LogP3 : Rat := ((6644297013863919099054987127298458160538250967473264981931839129 : Rat) / 2228339826185355563059983632068045910947088854232483211597364276836814489)
def q11EdgeS004G029082P04LogP4 : Rat := ((12491043403593351442102922144845407472625735872585583795038359518844621836146543347361 : Rat) / 2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481)
def q11EdgeS004G029082P04LogP5 : Rat := ((23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049 : Rat) / 3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649)
def q11EdgeS004G029082P04LogP6 : Rat := ((44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641 : Rat) / 4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121)
theorem q11EdgeS004G029082P04LogH6_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 6 0 = q11EdgeS004G029082P04LogH6 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082P04LogH5_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 5 1 = q11EdgeS004G029082P04LogH5 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1879964633960473748809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1306152263700264885478729 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH6)) = q11EdgeS004G029082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 5 0 q11EdgeS004G029082P04LogH6 q11EdgeS004G029082P04LogH5 q11EdgeS004G029082P04LogH6_exact hBridge32
theorem q11EdgeS004G029082P04LogH4_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 4 2 = q11EdgeS004G029082P04LogH4 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH4 = N3.frac (1307690416582596182182300) (11755370373302383969308561) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1879964633960473748809 : Int) * (1 : Int) * (1306152263700264885478729 : Int) = (170905875814588522619 : Int) * 1306152263700264885478729 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH5) = N3.frac (170905875814588522619) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11755370373302383969308561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1306152263700264885478729 + (170905875814588522619 : Int) * 9) * (11755370373302383969308561 : Int) = (1307690416582596182182300 : Int) * 9 * 1306152263700264885478729 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH5)) = N3.frac (1307690416582596182182300) (11755370373302383969308561) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11755370373302383969308561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11755370373302383969308561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1307690416582596182182300 : Int) * 11755370373302383969308561 = (1307690416582596182182300 : Int) * 11755370373302383969308561 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH5)) = q11EdgeS004G029082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 4 1 q11EdgeS004G029082P04LogH5 q11EdgeS004G029082P04LogH4 q11EdgeS004G029082P04LogH5_exact hBridge32
theorem q11EdgeS004G029082P04LogH3_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 3 3 = q11EdgeS004G029082P04LogH3 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH3 = N3.frac (15371512505871346932065578844043899387105124263869) (107480125366067556851195560255505460813965221692783) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P04LogH4 = N3.frac (1307690416582596182182300) (11755370373302383969308561) := rfl
  have hInt19 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11755370373302383969308561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15354303623723936693027937179357922973423603098969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1879964633960473748809 : Int) * (1307690416582596182182300 : Int) * (15354303623723936693027937179357922973423603098969 : Int) = (2458411735344319862520237812282344811645880700 : Int) * 1306152263700264885478729 * 11755370373302383969308561 := rfl
  have hBridge23 : ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH4) = N3.frac (2458411735344319862520237812282344811645880700) (15354303623723936693027937179357922973423603098969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15354303623723936693027937179357922973423603098969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (107480125366067556851195560255505460813965221692783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15354303623723936693027937179357922973423603098969 + (2458411735344319862520237812282344811645880700 : Int) * 7) * (107480125366067556851195560255505460813965221692783 : Int) = (15371512505871346932065578844043899387105124263869 : Int) * 7 * 15354303623723936693027937179357922973423603098969 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH4)) = N3.frac (15371512505871346932065578844043899387105124263869) (107480125366067556851195560255505460813965221692783) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (107480125366067556851195560255505460813965221692783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (107480125366067556851195560255505460813965221692783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15371512505871346932065578844043899387105124263869 : Int) * 107480125366067556851195560255505460813965221692783 = (15371512505871346932065578844043899387105124263869 : Int) * 107480125366067556851195560255505460813965221692783 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH4)) = q11EdgeS004G029082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 3 2 q11EdgeS004G029082P04LogH4 q11EdgeS004G029082P04LogH3 q11EdgeS004G029082P04LogH4_exact hBridge32
theorem q11EdgeS004G029082P04LogH2_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 2 4 = q11EdgeS004G029082P04LogH2 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH2 = N3.frac (140529898549084996829387643920658766395213284890020658110238794665421722912) (701927045248387002363894844101434461948332989083232211653169747203596564035) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P04LogH3 = N3.frac (15371512505871346932065578844043899387105124263869) (107480125366067556851195560255505460813965221692783) := rfl
  have hInt19 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (107480125366067556851195560255505460813965221692783 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (140385409049677400472778968820286892389666597816646442330633949440719312807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1879964633960473748809 : Int) * (15371512505871346932065578844043899387105124263869 : Int) * (140385409049677400472778968820286892389666597816646442330633949440719312807 : Int) = (28897899881519271321735020074374801109337414674843155920969044940482021 : Int) * 1306152263700264885478729 * 107480125366067556851195560255505460813965221692783 := rfl
  have hBridge23 : ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH3) = N3.frac (28897899881519271321735020074374801109337414674843155920969044940482021) (140385409049677400472778968820286892389666597816646442330633949440719312807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (140385409049677400472778968820286892389666597816646442330633949440719312807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (701927045248387002363894844101434461948332989083232211653169747203596564035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 140385409049677400472778968820286892389666597816646442330633949440719312807 + (28897899881519271321735020074374801109337414674843155920969044940482021 : Int) * 5) * (701927045248387002363894844101434461948332989083232211653169747203596564035 : Int) = (140529898549084996829387643920658766395213284890020658110238794665421722912 : Int) * 5 * 140385409049677400472778968820286892389666597816646442330633949440719312807 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH3)) = N3.frac (140529898549084996829387643920658766395213284890020658110238794665421722912) (701927045248387002363894844101434461948332989083232211653169747203596564035) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (701927045248387002363894844101434461948332989083232211653169747203596564035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (701927045248387002363894844101434461948332989083232211653169747203596564035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140529898549084996829387643920658766395213284890020658110238794665421722912 : Int) * 701927045248387002363894844101434461948332989083232211653169747203596564035 = (140529898549084996829387643920658766395213284890020658110238794665421722912 : Int) * 701927045248387002363894844101434461948332989083232211653169747203596564035 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH3)) = q11EdgeS004G029082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 2 3 q11EdgeS004G029082P04LogH3 q11EdgeS004G029082P04LogH2 q11EdgeS004G029082P04LogH3_exact hBridge32
theorem q11EdgeS004G029082P04LogH1_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 1 5 = q11EdgeS004G029082P04LogH1 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH1 = N3.frac (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313) (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P04LogH2 = N3.frac (140529898549084996829387643920658766395213284890020658110238794665421722912) (701927045248387002363894844101434461948332989083232211653169747203596564035) := rfl
  have hInt19 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (701927045248387002363894844101434461948332989083232211653169747203596564035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1879964633960473748809 : Int) * (140529898549084996829387643920658766395213284890020658110238794665421722912 : Int) * (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) = (264191239286333087029354022419535768220749020005472026898071005924136271802968964386232288011808 : Int) * 1306152263700264885478729 * 701927045248387002363894844101434461948332989083232211653169747203596564035 := rfl
  have hBridge23 : ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH2) = N3.frac (264191239286333087029354022419535768220749020005472026898071005924136271802968964386232288011808) (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 + (264191239286333087029354022419535768220749020005472026898071005924136271802968964386232288011808 : Int) * 3) * (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) = (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313 : Int) * 3 * 916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH2)) = N3.frac (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313) (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313 : Int) * 916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 = (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313 : Int) * 916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH2)) = q11EdgeS004G029082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 1 4 q11EdgeS004G029082P04LogH2 q11EdgeS004G029082P04LogH1 q11EdgeS004G029082P04LogH2_exact hBridge32
theorem q11EdgeS004G029082P04LogH0_exact : hsum (q11EdgeS004G029082P04LogY ^ 2) 0 6 = q11EdgeS004G029082P04LogH0 := by
  have hBridge1 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt2 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge6 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge8 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082P04LogH0 = N3.frac (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652) (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082P04LogH1 = N3.frac (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313) (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515) := rfl
  have hInt19 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1879964633960473748809 : Int) * (305872057607159313817920005091647347912037905493918786587372071034439076344088162502517895780982313 : Int) * (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) = (575028650818180199400108523575474639516128553146441441227186891662474869406226626339416125361420408700906575975633815217 : Int) * 1306152263700264885478729 * 916823599103618942192671953207683436431451469421739943681422000085544820216855580614394990478911515 := rfl
  have hBridge23 : ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH1) = N3.frac (575028650818180199400108523575474639516128553146441441227186891662474869406226626339416125361420408700906575975633815217) (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 + (575028650818180199400108523575474639516128553146441441227186891662474869406226626339416125361420408700906575975633815217 : Int) * 1) * (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) = (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652 : Int) * 1 * 1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH1)) = N3.frac (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652) (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652 : Int) * 1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 = (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652 : Int) * 1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082P04LogY ^ 2) * q11EdgeS004G029082P04LogH1)) = q11EdgeS004G029082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 0 5 q11EdgeS004G029082P04LogH1 q11EdgeS004G029082P04LogH0 q11EdgeS004G029082P04LogH1_exact hBridge32
theorem q11EdgeS004G029082P04LogP0_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P04LogP0 := by
  have hBridge1 : q11EdgeS004G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082P04LogP1_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P04LogP1 := by
  have hBridge1 : q11EdgeS004G029082P04LogP1 = N3.frac (1879964633960473748809) (1306152263700264885478729) := rfl
  have hBridge2 : q11EdgeS004G029082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt4 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge8 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge10 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1879964633960473748809 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1 * 1306152263700264885478729 := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogP0 * (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1879964633960473748809 : Int) * 1306152263700264885478729 = (1879964633960473748809 : Int) * 1306152263700264885478729 := rfl
  have hBridge19 : (q11EdgeS004G029082P04LogP0 * (q11EdgeS004G029082P04LogY ^ 2)) = q11EdgeS004G029082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 0 q11EdgeS004G029082P04LogP0 q11EdgeS004G029082P04LogP1 q11EdgeS004G029082P04LogP0_exact hBridge19
theorem q11EdgeS004G029082P04LogP2_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P04LogP2 := by
  have hBridge1 : q11EdgeS004G029082P04LogP2 = N3.frac (3534267024942138047294201566345214028918481) (1706033735969326299225326353261991441491511455441) := rfl
  have hBridge2 : q11EdgeS004G029082P04LogP1 = N3.frac (1879964633960473748809) (1306152263700264885478729) := rfl
  have hBridge3 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt4 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge8 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge10 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge9.trans hBridge8
  have hInt11 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1706033735969326299225326353261991441491511455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1879964633960473748809 : Int) * (1879964633960473748809 : Int) * (1706033735969326299225326353261991441491511455441 : Int) = (3534267024942138047294201566345214028918481 : Int) * 1306152263700264885478729 * 1306152263700264885478729 := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogP1 * (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (3534267024942138047294201566345214028918481) (1706033735969326299225326353261991441491511455441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1706033735969326299225326353261991441491511455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1706033735969326299225326353261991441491511455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3534267024942138047294201566345214028918481 : Int) * 1706033735969326299225326353261991441491511455441 = (3534267024942138047294201566345214028918481 : Int) * 1706033735969326299225326353261991441491511455441 := rfl
  have hBridge19 : (q11EdgeS004G029082P04LogP1 * (q11EdgeS004G029082P04LogY ^ 2)) = q11EdgeS004G029082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 1 q11EdgeS004G029082P04LogP1 q11EdgeS004G029082P04LogP2 q11EdgeS004G029082P04LogP1_exact hBridge19
theorem q11EdgeS004G029082P04LogP3_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P04LogP3 := by
  have hBridge1 : q11EdgeS004G029082P04LogP3 = N3.frac (6644297013863919099054987127298458160538250967473264981931839129) (2228339826185355563059983632068045910947088854232483211597364276836814489) := rfl
  have hBridge2 : q11EdgeS004G029082P04LogP2 = N3.frac (3534267024942138047294201566345214028918481) (1706033735969326299225326353261991441491511455441) := rfl
  have hBridge3 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt4 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge8 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge10 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge9.trans hBridge8
  have hInt11 : (1706033735969326299225326353261991441491511455441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2228339826185355563059983632068045910947088854232483211597364276836814489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3534267024942138047294201566345214028918481 : Int) * (1879964633960473748809 : Int) * (2228339826185355563059983632068045910947088854232483211597364276836814489 : Int) = (6644297013863919099054987127298458160538250967473264981931839129 : Int) * 1706033735969326299225326353261991441491511455441 * 1306152263700264885478729 := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogP2 * (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (6644297013863919099054987127298458160538250967473264981931839129) (2228339826185355563059983632068045910947088854232483211597364276836814489) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2228339826185355563059983632068045910947088854232483211597364276836814489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2228339826185355563059983632068045910947088854232483211597364276836814489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6644297013863919099054987127298458160538250967473264981931839129 : Int) * 2228339826185355563059983632068045910947088854232483211597364276836814489 = (6644297013863919099054987127298458160538250967473264981931839129 : Int) * 2228339826185355563059983632068045910947088854232483211597364276836814489 := rfl
  have hBridge19 : (q11EdgeS004G029082P04LogP2 * (q11EdgeS004G029082P04LogY ^ 2)) = q11EdgeS004G029082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 2 q11EdgeS004G029082P04LogP2 q11EdgeS004G029082P04LogP3 q11EdgeS004G029082P04LogP2_exact hBridge19
theorem q11EdgeS004G029082P04LogP4_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P04LogP4 := by
  have hBridge1 : q11EdgeS004G029082P04LogP4 = N3.frac (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361) (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481) := rfl
  have hBridge2 : q11EdgeS004G029082P04LogP3 = N3.frac (6644297013863919099054987127298458160538250967473264981931839129) (2228339826185355563059983632068045910947088854232483211597364276836814489) := rfl
  have hBridge3 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt4 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge8 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge10 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge9.trans hBridge8
  have hInt11 : (2228339826185355563059983632068045910947088854232483211597364276836814489 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6644297013863919099054987127298458160538250967473264981931839129 : Int) * (1879964633960473748809 : Int) * (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 : Int) = (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361 : Int) * 2228339826185355563059983632068045910947088854232483211597364276836814489 * 1306152263700264885478729 := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogP3 * (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361) (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361 : Int) * 2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 = (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361 : Int) * 2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 := rfl
  have hBridge19 : (q11EdgeS004G029082P04LogP3 * (q11EdgeS004G029082P04LogY ^ 2)) = q11EdgeS004G029082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 3 q11EdgeS004G029082P04LogP3 q11EdgeS004G029082P04LogP4 q11EdgeS004G029082P04LogP3_exact hBridge19
theorem q11EdgeS004G029082P04LogP5_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P04LogP5 := by
  have hBridge1 : q11EdgeS004G029082P04LogP5 = N3.frac (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049) (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649) := rfl
  have hBridge2 : q11EdgeS004G029082P04LogP4 = N3.frac (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361) (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481) := rfl
  have hBridge3 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt4 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge8 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge10 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge9.trans hBridge8
  have hInt11 : (2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12491043403593351442102922144845407472625735872585583795038359518844621836146543347361 : Int) * (1879964633960473748809 : Int) * (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 : Int) = (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049 : Int) * 2910551108265456959341815724468836306131591966418222043433085714557285143545573271791730128504481 * 1306152263700264885478729 := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogP4 * (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049) (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049 : Int) * 3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 = (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049 : Int) * 3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 := rfl
  have hBridge19 : (q11EdgeS004G029082P04LogP4 * (q11EdgeS004G029082P04LogY ^ 2)) = q11EdgeS004G029082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 4 q11EdgeS004G029082P04LogP4 q11EdgeS004G029082P04LogP5 q11EdgeS004G029082P04LogP4_exact hBridge19
theorem q11EdgeS004G029082P04LogP6_exact : (q11EdgeS004G029082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P04LogP6 := by
  have hBridge1 : q11EdgeS004G029082P04LogP6 = N3.frac (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641) (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121) := rfl
  have hBridge2 : q11EdgeS004G029082P04LogP5 = N3.frac (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049) (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649) := rfl
  have hBridge3 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hInt4 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge8 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge10 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge9.trans hBridge8
  have hInt11 : (3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23482719840020765109478277819246689251883430497060274380484583213077080335237225913591725315039839147043049 : Int) * (1879964633960473748809 : Int) * (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 : Int) = (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641 : Int) * 3801622918676241350682909587658715222905449064686086305695460206782533827108608170584526290946147053010311782138506684649 * 1306152263700264885478729 := rfl
  have hBridge15 : (q11EdgeS004G029082P04LogP5 * (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641) (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641 : Int) * 4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 = (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641 : Int) * 4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 := rfl
  have hBridge19 : (q11EdgeS004G029082P04LogP5 * (q11EdgeS004G029082P04LogY ^ 2)) = q11EdgeS004G029082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04LogY ^ 2) 5 q11EdgeS004G029082P04LogP5 q11EdgeS004G029082P04LogP6 q11EdgeS004G029082P04LogP5_exact hBridge19
def q11EdgeS004G029082P04LogPositive : QI := ⟨((845590662737 : Rat) / 1099511627776), ((845590662739 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P04LogPositive_exact : logPos q11EdgeS004G029082P04LogArgument q11EdgeS004G029082P04LogK = q11EdgeS004G029082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082P04LogArgument q11EdgeS004G029082P04LogK q11EdgeS004G029082P04LogDown q11EdgeS004G029082P04LogUp q11EdgeS004G029082P04LogY q11EdgeS004G029082P04LogH0 q11EdgeS004G029082P04LogP6 q11EdgeS004G029082P04LogPositive
    q11EdgeS004G029082P04LogDown_exact q11EdgeS004G029082P04LogUp_exact q11EdgeS004G029082P04LogY_exact q11EdgeS004G029082P04LogH0_exact q11EdgeS004G029082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P04LogDown = N3.frac (593114372835) (549755813888) := rfl
  have hBridge5 : q11EdgeS004G029082P04LogUp = N3.frac (1186228745671) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P04LogY = N3.frac (43358558947) (1142870186723) := rfl
  have hBridge7 : q11EdgeS004G029082P04LogH0 = N3.frac (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652) (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435) := rfl
  have hBridge8 : q11EdgeS004G029082P04LogP6 = N3.frac (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641) (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (593114372835 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 593114372834 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1142870186723 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1142870186722 rfl
  have hInt15 : (0 : Int) * 1142870186723 ≤ (43358558947 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43358558947 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS004G029082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (43358558947 : Int) * (1198086248033834205664516628636070769854732583929263627735297152028160630408617800360465197773397742106949117949605239479652 : Int) * (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) = (51947293208965063256729865548978782685210093367218601881463945678774223297556735593722708125999879149620857308947614551358542849046444 : Int) * 1142870186723 * 1197511219383016025465116520112495295215216455376117186294069965136498155539211573734125781648036321698248211373629605664435 := rfl
  have hBridge21 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0) = N3.frac (51947293208965063256729865548978782685210093367218601881463945678774223297556735593722708125999879149620857308947614551358542849046444) (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (51947293208965063256729865548978782685210093367218601881463945678774223297556735593722708125999879149620857308947614551358542849046444 : Int) * (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) = (103894586417930126513459731097957565370420186734437203762927891357548446595113471187445416251999758299241714617895229102717085698092888 : Int) * 1 * 1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) = N3.frac (103894586417930126513459731097957565370420186734437203762927891357548446595113471187445416251999758299241714617895229102717085698092888) (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5674920061824830171375458093389272496464847742025156099475675371620804799434675726014663728801613274366323406445871976852767993042010641651092395810097906483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (43358558947 : Int) * (44146682808440992348395760395037173291087138891305292457969681830584581801839822164445310427282764901668319503230807260335478641 : Int) * (5674920061824830171375458093389272496464847742025156099475675371620804799434675726014663728801613274366323406445871976852767993042010641651092395810097906483 : Int) = (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * 1142870186723 * 4965498380963780642308788593247998459508807989676867747899497651161466204915888548570884067304616951224839590583486402068858697435848417000331121 := rfl
  have hBridge31 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) = N3.frac (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027) (5674920061824830171375458093389272496464847742025156099475675371620804799434675726014663728801613274366323406445871976852767993042010641651092395810097906483) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1142870186723 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (43358558947 : Int) * (43358558947 : Int) * (1306152263700264885478729 : Int) = (1879964633960473748809 : Int) * 1142870186723 * 1142870186723 := rfl
  have hBridge36 : (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) = N3.frac (1879964633960473748809) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS004G029082P04LogY ^ 2) = (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogY) := pow_two q11EdgeS004G029082P04LogY
  have hBridge38 : (q11EdgeS004G029082P04LogY ^ 2) = N3.frac (1879964633960473748809) (1306152263700264885478729) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1306152263700264885478729 - (1879964633960473748809 : Int) * 1) * (1306152263700264885478729 : Int) = (1304272299066304411729920 : Int) * 1 * 1306152263700264885478729 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2)) = N3.frac (1304272299066304411729920) (1306152263700264885478729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5674920061824830171375458093389272496464847742025156099475675371620804799434675726014663728801613274366323406445871976852767993042010641651092395810097906483 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1306152263700264885478729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5666752063871391182648663657956449375311953928129762038666305879681105253532230797660905966851314117192019369840554471623973164701183371101947231693795491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1304272299066304411729920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * 1306152263700264885478729 * (5666752063871391182648663657956449375311953928129762038666305879681105253532230797660905966851314117192019369840554471623973164701183371101947231693795491840 : Int) = (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * 5674920061824830171375458093389272496464847742025156099475675371620804799434675726014663728801613274366323406445871976852767993042010641651092395810097906483 * (1304272299066304411729920 : Int) := rfl
  have hBridge49 : ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))) = N3.frac (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027) (5666752063871391182648663657956449375311953928129762038666305879681105253532230797660905966851314117192019369840554471623973164701183371101947231693795491840) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (5666752063871391182648663657956449375311953928129762038666305879681105253532230797660905966851314117192019369840554471623973164701183371101947231693795491840 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * (2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 : Int) = (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * 1 * 5666752063871391182648663657956449375311953928129762038666305879681105253532230797660905966851314117192019369840554471623973164701183371101947231693795491840 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2)))) = N3.frac (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027) (2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS004G029082P04LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082P04LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS004G029082P04LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS004G029082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1186228745671 : Int) * 549755813888 - (593114372835 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS004G029082P04LogUp - q11EdgeS004G029082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1186228745670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (593114372835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1186228745670 : Int) = (1 : Int) * 1099511627776 * (593114372835 : Int) := rfl
  have hBridge76 : ((q11EdgeS004G029082P04LogUp - q11EdgeS004G029082P04LogDown) / q11EdgeS004G029082P04LogDown) = N3.frac (1) (1186228745670) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((103894586417930126513459731097957565370420186734437203762927891357548446595113471187445416251999758299241714617895229102717085698092888 : Int) * 2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 - (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * 1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505) * (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 : Int) = (903378873919043794383527636895678154365098541486513456476468632706740752903517100032176273837201656134951369568090981524158116537572812722086278630589464413 : Int) * 1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 * 2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) = N3.frac (903378873919043794383527636895678154365098541486513456476468632706740752903517100032176273837201656134951369568090981524158116537572812722086278630589464413) (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS004G029082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((903378873919043794383527636895678154365098541486513456476468632706740752903517100032176273837201656134951369568090981524158116537572812722086278630589464413 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864) * (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 : Int) = (4363992036594832527019141414440594203083124480183804649652678333338385853300270943213289021427715423298226334327004910466767684840438149178548843967576481964567005845395969 : Int) * 11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogK : Rat) * L2.lo)) = N3.frac (4363992036594832527019141414440594203083124480183804649652678333338385853300270943213289021427715423298226334327004910466767684840438149178548843967576481964567005845395969) (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (59500896670649607417810968408542718440775516245362501405996211736651605162088423375439512651938798230516203383325821952051718229362425396570445932784852664320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((103894586417930126513459731097957565370420186734437203762927891357548446595113471187445416251999758299241714617895229102717085698092888 : Int) * 2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 + (1914136548864300275909093537973107284397855701332236748811952969590236457524415402369099119719053519026128489823262713543651425651257951027 : Int) * 1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505) * (59500896670649607417810968408542718440775516245362501405996211736651605162088423375439512651938798230516203383325821952051718229362425396570445932784852664320 : Int) = (4516894369595219052311373236779002360007421302303073227092282619487647214619610222950812585211455180176919876040702706718187155264898032443791270505781265199 : Int) * 1368599870899154941878219040263919483008073438826565245894633117443175747203443828021723014429259597645563029794580839743953686930296505 * 2833376031935695591324331828978224687655976964064881019333152939840552626766115398830452983425657058596009684920277235811986582350591685550973615846897745920 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) = N3.frac (4516894369595219052311373236779002360007421302303073227092282619487647214619610222950812585211455180176919876040702706718187155264898032443791270505781265199) (59500896670649607417810968408542718440775516245362501405996211736651605162088423375439512651938798230516203383325821952051718229362425396570445932784852664320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (59500896670649607417810968408542718440775516245362501405996211736651605162088423375439512651938798230516203383325821952051718229362425396570445932784852664320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1186228745670 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4516894369595219052311373236779002360007421302303073227092282619487647214619610222950812585211455180176919876040702706718187155264898032443791270505781265199 : Int) * 1186228745670 + (1 : Int) * 59500896670649607417810968408542718440775516245362501405996211736651605162088423375439512651938798230516203383325821952051718229362425396570445932784852664320) * (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 : Int) = (903378873929075753607783669375049507252953984429974693416282835316627294659537134890099207730165337858606086913538833503593737493049576577896167480242077859 : Int) * 59500896670649607417810968408542718440775516245362501405996211736651605162088423375439512651938798230516203383325821952051718229362425396570445932784852664320 * 1186228745670 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogUp - q11EdgeS004G029082P04LogDown) / q11EdgeS004G029082P04LogDown)) = N3.frac (903378873929075753607783669375049507252953984429974693416282835316627294659537134890099207730165337858606086913538833503593737493049576577896167480242077859) (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS004G029082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((903378873929075753607783669375049507252953984429974693416282835316627294659537134890099207730165337858606086913538833503593737493049576577896167480242077859 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864) * (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 : Int) = (4363992036599616137952519735045634407308386948819921526554290284145460896996302168992466331858900843524677550011817271051760504451101528965145253047855402388701302828426751 : Int) * 11900179334129921483562193681708543688155103249072500281199242347330321032417684675087902530387759646103240676665164390410343645872485079314089186556970532864 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogUp - q11EdgeS004G029082P04LogDown) / q11EdgeS004G029082P04LogDown)) + ((q11EdgeS004G029082P04LogK : Rat) * L2.hi)) = N3.frac (4363992036599616137952519735045634407308386948819921526554290284145460896996302168992466331858900843524677550011817271051760504451101528965145253047855402388701302828426751) (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (845590662737 : Int) * 5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 ≤ (4363992036594832527019141414440594203083124480183804649652678333338385853300270943213289021427715423298226334327004910466767684840438149178548843967576481964567005845395969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4937068081970032822418883200472478753009294395856531816970447137709766721800619163379267129749413937978346230098267395142481426885117290002711110984990952093828870458834944 rfl
  have hInt114 : (4363992036594832527019141414440594203083124480183804649652678333338385853300270943213289021427715423298226334327004910466767684840438149178548843967576481964567005845395969 : Int) * 1099511627776 < ((845590662737 : Int)+1) * 5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737379613824035267811197252307550395166471237284270700538652034563068548326526925739643912648924211141622506867467272831200807818177978682672297827041047906171129541165055 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogK : Rat) * L2.lo))) = N3.frac (845590662737) 1099511627776 := root129_rdn_cert (845590662737 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((845590662739 : Int)-1) * 5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 < (4363992036599616137952519735045634407308386948819921526554290284145460896996302168992466331858900843524677550011817271051760504451101528965145253047855402388701302828426751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4522256230181832711465758885334259475770542708592500729643266197046551859061291592578701913815046478320478641063051414561226468536135275931190557812832143535409837193035775 rfl
  have hInt118 : (4363992036599616137952519735045634407308386948819921526554290284145460896996302168992466331858900843524677550011817271051760504451101528965145253047855402388701302828426751 : Int) * 1099511627776 ≤ (845590662739 : Int) * 5674447695794068090230080452780029148175765633140802517509099172272835270127146089118911042398338149119968736965734667973682234703295268685383408812032000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1152191465612235378764321567445769672405222924548301787865832975226283411065854496540209128583291670799490095902683253412455766167159992754192850999199856464590162806964224 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogUp - q11EdgeS004G029082P04LogDown) / q11EdgeS004G029082P04LogDown)) + ((q11EdgeS004G029082P04LogK : Rat) * L2.hi))) = N3.frac (845590662739) 1099511627776 := root129_rup_cert (845590662739 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS004G029082P04LogPositive.lo = N3.frac (845590662737) (1099511627776) := rfl
  have hBridge121 : q11EdgeS004G029082P04LogPositive.hi = N3.frac (845590662739) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (845590662737 : Int) * 1099511627776 = (845590662737 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) - ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogK : Rat) * L2.lo))) = q11EdgeS004G029082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (845590662739 : Int) * 1099511627776 = (845590662739 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogH0)) + ((2 : Rat) * ((q11EdgeS004G029082P04LogY * q11EdgeS004G029082P04LogP6) / ((1 : Rat) - (q11EdgeS004G029082P04LogY ^ 2))))) + ((q11EdgeS004G029082P04LogUp - q11EdgeS004G029082P04LogDown) / q11EdgeS004G029082P04LogDown)) + ((q11EdgeS004G029082P04LogK : Rat) * L2.hi))) = q11EdgeS004G029082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS004G029082P04LogValue : QI := ⟨((845590662737 : Rat) / 1099511627776), ((845590662739 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082P04LogValue_exact : logI q11EdgeS004G029082P04LogArgument = q11EdgeS004G029082P04LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082P04LogArgument q11EdgeS004G029082P04LogK q11EdgeS004G029082P04LogPositive q11EdgeS004G029082P04LogValue q11EdgeS004G029082P04LogK_exact q11EdgeS004G029082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P04LogArgument = N3.frac (326988180440753304957914097686583231195241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (326988180440753304957914097686583231195241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326988180440753304957914097686583231195240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P04LogPositive.lo = N3.frac (845590662737) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082P04LogPositive.hi = N3.frac (845590662739) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082P04LogValue.lo = N3.frac (845590662737) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082P04LogValue.hi = N3.frac (845590662739) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (845590662737 : Int) * 1099511627776 = (845590662737 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082P04LogPositive.lo = q11EdgeS004G029082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (845590662739 : Int) * 1099511627776 = (845590662739 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082P04LogPositive.hi = q11EdgeS004G029082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082P04AtanMagnitude : Rat := ((448503908733316673171 : Rat) / 354728662912500000000)
def q11EdgeS004G029082P04AtanReduced : Rat := ((354728662912500000000 : Rat) / 448503908733316673171)
def q11EdgeS004G029082P04AtanRatio : Rat := ((73402925450049980487 : Rat) / 2858201623670766692684)
def q11EdgeS004G029082P04AtanDown : Rat := ((3529639467 : Rat) / 137438953472)
def q11EdgeS004G029082P04AtanUp : Rat := ((28237115737 : Rat) / 1099511627776)
def q11EdgeS004G029082P04AtanIndex : Nat := 3
theorem q11EdgeS004G029082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082P04AtanArgument = q11EdgeS004G029082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082P04AtanArgument = N3.frac (448503908733316673171) (354728662912500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (0 : Int) * 354728662912500000000 ≤ (448503908733316673171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448503908733316673171 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082P04AtanMagnitude = N3.frac (448503908733316673171) (354728662912500000000) := rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (448503908733316673171 : Int) * 354728662912500000000 = (448503908733316673171 : Int) * 354728662912500000000 := rfl
  have hBridge11 : q11EdgeS004G029082P04AtanArgument = q11EdgeS004G029082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082P04AtanMagnitude = q11EdgeS004G029082P04AtanReduced := by
  have hBridge1 : q11EdgeS004G029082P04AtanMagnitude = N3.frac (448503908733316673171) (354728662912500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt5 : (1 : Int) * 354728662912500000000 < (448503908733316673171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93775245820816673170 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (354728662912500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 354728662912500000000 * (448503908733316673171 : Int) = (354728662912500000000 : Int) * 1 * (448503908733316673171 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082P04AtanMagnitude) = N3.frac (354728662912500000000) (448503908733316673171) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082P04AtanReduced = N3.frac (354728662912500000000) (448503908733316673171) := rfl
  have hInt14 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (354728662912500000000 : Int) * 448503908733316673171 = (354728662912500000000 : Int) * 448503908733316673171 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082P04AtanMagnitude) = q11EdgeS004G029082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082P04AtanIndex_exact : atIdx q11EdgeS004G029082P04AtanReduced = q11EdgeS004G029082P04AtanIndex := by
  have hBridge1 : q11EdgeS004G029082P04AtanReduced = N3.frac (354728662912500000000) (448503908733316673171) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (448503908733316673171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448503908733316673170 rfl
  have hInt12 : (1 : Int) * 448503908733316673171 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2389325394566683326829 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (448503908733316673171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448503908733316673170 rfl
  have hInt24 : (3 : Int) * 448503908733316673171 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1492317577100049980487 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P04AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt35 : 0 < (448503908733316673171 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 448503908733316673170 rfl
  have hInt36 : (5 : Int) * 448503908733316673171 ≤ (354728662912500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595309759633416634145 rfl
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082P04AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS004G029082P04AtanIndex]
theorem q11EdgeS004G029082P04AtanRatio_exact : (q11EdgeS004G029082P04AtanReduced - (q11EdgeS004G029082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082P04AtanReduced * ((q11EdgeS004G029082P04AtanIndex : Rat) / 4)) = q11EdgeS004G029082P04AtanRatio := by
  have hBridge1 : q11EdgeS004G029082P04AtanReduced = N3.frac (354728662912500000000) (448503908733316673171) := rfl
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS004G029082P04AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS004G029082P04AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G029082P04AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1794015634933266692684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((354728662912500000000 : Int) * 4 - (3 : Int) * 448503908733316673171) * (1794015634933266692684 : Int) = (73402925450049980487 : Int) * 448503908733316673171 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082P04AtanReduced - ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (73402925450049980487) (1794015634933266692684) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (354728662912500000000 : Int) * (3 : Int) * (448503908733316673171 : Int) = (266046497184375000000 : Int) * 448503908733316673171 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082P04AtanReduced * ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (266046497184375000000) (448503908733316673171) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 448503908733316673171 + (266046497184375000000 : Int) * 1) * (448503908733316673171 : Int) = (714550405917691673171 : Int) * 1 * 448503908733316673171 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082P04AtanReduced * ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (714550405917691673171) (448503908733316673171) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1794015634933266692684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (448503908733316673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2858201623670766692684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (714550405917691673171 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (73402925450049980487 : Int) * 448503908733316673171 * (2858201623670766692684 : Int) = (73402925450049980487 : Int) * 1794015634933266692684 * (714550405917691673171 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P04AtanReduced - ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P04AtanReduced * ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (73402925450049980487) (2858201623670766692684) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082P04AtanRatio = N3.frac (73402925450049980487) (2858201623670766692684) := rfl
  have hInt35 : (2858201623670766692684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2858201623670766692684 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (73402925450049980487 : Int) * 2858201623670766692684 = (73402925450049980487 : Int) * 2858201623670766692684 := rfl
  have hBridge38 : ((q11EdgeS004G029082P04AtanReduced - ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082P04AtanReduced * ((q11EdgeS004G029082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082P04AtanDown_exact : rdn q11EdgeS004G029082P04AtanRatio = q11EdgeS004G029082P04AtanDown := by
  have hBridge1 : q11EdgeS004G029082P04AtanRatio = N3.frac (73402925450049980487) (2858201623670766692684) := rfl
  have hInt2 : 0 < (2858201623670766692684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (28237115736 : Int) * 2858201623670766692684 ≤ (73402925450049980487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 690275164646354731488 rfl
  have hInt4 : (73402925450049980487 : Int) * 1099511627776 < ((28237115736 : Int)+1) * 2858201623670766692684 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2167926459024411961195 rfl
  have hBridge5 : (rdn q11EdgeS004G029082P04AtanRatio) = N3.frac (28237115736) 1099511627776 := root129_rdn_cert (28237115736 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28237115736 : Int) * 137438953472 = (3529639467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082P04AtanRatio) = q11EdgeS004G029082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082P04AtanUp_exact : rup q11EdgeS004G029082P04AtanRatio = q11EdgeS004G029082P04AtanUp := by
  have hBridge1 : q11EdgeS004G029082P04AtanRatio = N3.frac (73402925450049980487) (2858201623670766692684) := rfl
  have hInt2 : 0 < (2858201623670766692684 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((28237115737 : Int)-1) * 2858201623670766692684 < (73402925450049980487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 690275164646354731487 rfl
  have hInt4 : (73402925450049980487 : Int) * 1099511627776 ≤ (28237115737 : Int) * 2858201623670766692684 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2167926459024411961196 rfl
  have hBridge5 : (rup q11EdgeS004G029082P04AtanRatio) = N3.frac (28237115737) 1099511627776 := root129_rup_cert (28237115737 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082P04AtanUp = N3.frac (28237115737) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (28237115737 : Int) * 1099511627776 = (28237115737 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082P04AtanRatio) = q11EdgeS004G029082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082P04AtanH0 : Rat := ((925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253 : Rat) / (385 * 2 ^ 370))
def q11EdgeS004G029082P04AtanH1 : Rat := ((48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449 : Rat) / (1155 * 2 ^ 296))
def q11EdgeS004G029082P04AtanH2 : Rat := ((518734607768981076247339756937786238252651606444304111960012573607333 : Rat) / (385 * 2 ^ 222))
def q11EdgeS004G029082P04AtanH3 : Rat := ((3922918848256626738513118324892546880745874135 : Rat) / (77 * 2 ^ 148))
def q11EdgeS004G029082P04AtanH4 : Rat := ((207672000053361353005823 : Rat) / (99 * 2 ^ 74))
def q11EdgeS004G029082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082P04AtanP1 : Rat := ((12458354767004044089 : Rat) / (1 * 2 ^ 74))
def q11EdgeS004G029082P04AtanP2 : Rat := ((155210603500532389679942660880655839921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS004G029082P04AtanP3 : Rat := ((1933668762010432269501315118000431471001677444002010276969 : Rat) / (1 * 2 ^ 222))
def q11EdgeS004G029082P04AtanP4 : Rat := ((24090331438999477297042427920136178228764809696385951994392568106961977286241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS004G029082P04AtanP5 : Rat := ((300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449 : Rat) / (1 * 2 ^ 370))
def q11EdgeS004G029082P04AtanP6 : Rat := ((3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS004G029082P04AtanH6_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 6 0 = q11EdgeS004G029082P04AtanH6 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082P04AtanH5_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 5 1 = q11EdgeS004G029082P04AtanH5 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-12458354767004044089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH6)) = q11EdgeS004G029082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P04AtanDown ^ 2) 5 0 q11EdgeS004G029082P04AtanH6 q11EdgeS004G029082P04AtanH5 q11EdgeS004G029082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_21005631d9c82d0a : q11EdgeS004G029082P04AtanH4 = N3.frac (207672000053361353005823) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanH4_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 4 2 = q11EdgeS004G029082P04AtanH4 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH4 = N3.frac (207672000053361353005823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_21005631d9c82d0a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12458354767004044089 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-12458354767004044089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH5) = N3.frac (-12458354767004044089) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-12458354767004044089 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207672000053361353005823 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH5)) = N3.frac (207672000053361353005823) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207672000053361353005823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207672000053361353005823 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH5)) = q11EdgeS004G029082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P04AtanDown ^ 2) 4 1 q11EdgeS004G029082P04AtanH5 q11EdgeS004G029082P04AtanH4 q11EdgeS004G029082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c9c613fc7473a9d7 : q11EdgeS004G029082P04AtanH3 = N3.frac (3922918848256626738513118324892546880745874135) (((77 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanH3_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 3 3 = q11EdgeS004G029082P04AtanH3 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH3 = N3.frac (3922918848256626738513118324892546880745874135) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c9c613fc7473a9d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P04AtanH4 = N3.frac (207672000053361353005823) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_21005631d9c82d0a
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-12458354767004044089 : Int) * (207672000053361353005823 : Int) * (((11 * 2 ^ 148 : Nat) : Int) : Int) = (-287472383537562056738298727652106329525583 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH4) = N3.frac (-287472383537562056738298727652106329525583) (((11 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 148 : Nat) : Int) + (-287472383537562056738298727652106329525583 : Int) * 7) * (((77 * 2 ^ 148 : Nat) : Int) : Int) = (3922918848256626738513118324892546880745874135 : Int) * 7 * ((11 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH4)) = N3.frac (3922918848256626738513118324892546880745874135) (((77 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (3922918848256626738513118324892546880745874135 : Int) * ((77 * 2 ^ 148 : Nat) : Int) = (3922918848256626738513118324892546880745874135 : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH4)) = q11EdgeS004G029082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P04AtanDown ^ 2) 3 2 q11EdgeS004G029082P04AtanH4 q11EdgeS004G029082P04AtanH3 q11EdgeS004G029082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3966f3f16469ad6b : q11EdgeS004G029082P04AtanH2 = N3.frac (518734607768981076247339756937786238252651606444304111960012573607333) (((385 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanH2_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 2 4 = q11EdgeS004G029082P04AtanH2 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH2 = N3.frac (518734607768981076247339756937786238252651606444304111960012573607333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3966f3f16469ad6b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P04AtanH3 = N3.frac (3922918848256626738513118324892546880745874135) (((77 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_c9c613fc7473a9d7
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-12458354767004044089 : Int) * (3922918848256626738513118324892546880745874135 : Int) * (((77 * 2 ^ 222 : Nat) : Int) : Int) = (-48873114733747960000056697468330442972684737920381660246384738015 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((77 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH3) = N3.frac (-48873114733747960000056697468330442972684737920381660246384738015) (((77 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 222 : Nat) : Int) + (-48873114733747960000056697468330442972684737920381660246384738015 : Int) * 5) * (((385 * 2 ^ 222 : Nat) : Int) : Int) = (518734607768981076247339756937786238252651606444304111960012573607333 : Int) * 5 * ((77 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH3)) = N3.frac (518734607768981076247339756937786238252651606444304111960012573607333) (((385 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (518734607768981076247339756937786238252651606444304111960012573607333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) = (518734607768981076247339756937786238252651606444304111960012573607333 : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH3)) = q11EdgeS004G029082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P04AtanDown ^ 2) 2 3 q11EdgeS004G029082P04AtanH3 q11EdgeS004G029082P04AtanH2 q11EdgeS004G029082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f71e23d023abe9c5 : q11EdgeS004G029082P04AtanH1 = N3.frac (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449) (((1155 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanH1_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 1 5 = q11EdgeS004G029082P04AtanH1 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH1 = N3.frac (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f71e23d023abe9c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P04AtanH2 = N3.frac (518734607768981076247339756937786238252651606444304111960012573607333) (((385 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3966f3f16469ad6b
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12458354767004044089 : Int) * (518734607768981076247339756937786238252651606444304111960012573607333 : Int) * (((385 * 2 ^ 296 : Nat) : Int) : Int) = (-6462579773508658434920033582826150531752214666546072980817178099152687721995198105704637 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((385 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH2) = N3.frac (-6462579773508658434920033582826150531752214666546072980817178099152687721995198105704637) (((385 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 296 : Nat) : Int) + (-6462579773508658434920033582826150531752214666546072980817178099152687721995198105704637 : Int) * 3) * (((1155 * 2 ^ 296 : Nat) : Int) : Int) = (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449 : Int) * 3 * ((385 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH2)) = N3.frac (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449) (((1155 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) = (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449 : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH2)) = q11EdgeS004G029082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P04AtanDown ^ 2) 1 4 q11EdgeS004G029082P04AtanH2 q11EdgeS004G029082P04AtanH1 q11EdgeS004G029082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_54af98e33829d3d8 : q11EdgeS004G029082P04AtanH0 = N3.frac (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253) (((385 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanH0_exact : hsum (-q11EdgeS004G029082P04AtanDown ^ 2) 0 6 = q11EdgeS004G029082P04AtanH0 := by
  have hBridge1 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge8 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (-12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082P04AtanH0 = N3.frac (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_54af98e33829d3d8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082P04AtanH1 = N3.frac (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449) (((1155 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f71e23d023abe9c5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-12458354767004044089 : Int) * (48996790441228045475529714276602183548705701578586952811989678028292341962389303898220885449 : Int) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (-203473132587123867021805691064417953154435267929844496793748968716660515293918225893042062683374179195138186987 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1155 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH1) = N3.frac (-203473132587123867021805691064417953154435267929844496793748968716660515293918225893042062683374179195138186987) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 370 : Nat) : Int) + (-203473132587123867021805691064417953154435267929844496793748968716660515293918225893042062683374179195138186987 : Int) * 1) * (((385 * 2 ^ 370 : Nat) : Int) : Int) = (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253 : Int) * 1 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH1)) = N3.frac (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253) (((385 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) = (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253 : Int) * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082P04AtanDown ^ 2)) * q11EdgeS004G029082P04AtanH1)) = q11EdgeS004G029082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082P04AtanDown ^ 2) 0 5 q11EdgeS004G029082P04AtanH1 q11EdgeS004G029082P04AtanH0 q11EdgeS004G029082P04AtanH1_exact hBridge33
theorem q11EdgeS004G029082P04AtanP0_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082P04AtanP0 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c7f93d6134286459 : q11EdgeS004G029082P04AtanP1 = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanP1_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082P04AtanP1 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP1 = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7f93d6134286459
  have hBridge2 : q11EdgeS004G029082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge10 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (12458354767004044089 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04AtanP0 * (q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (12458354767004044089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (12458354767004044089 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P04AtanP0 * (q11EdgeS004G029082P04AtanDown ^ 2)) = q11EdgeS004G029082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04AtanDown ^ 2) 0 q11EdgeS004G029082P04AtanP0 q11EdgeS004G029082P04AtanP1 q11EdgeS004G029082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7fccb8c5d96156ae : q11EdgeS004G029082P04AtanP2 = N3.frac (155210603500532389679942660880655839921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanP2_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082P04AtanP2 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP2 = N3.frac (155210603500532389679942660880655839921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7fccb8c5d96156ae
  have hBridge2 : q11EdgeS004G029082P04AtanP1 = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c7f93d6134286459
  have hBridge3 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge10 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (12458354767004044089 : Int) * (12458354767004044089 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (155210603500532389679942660880655839921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04AtanP1 * (q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (155210603500532389679942660880655839921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (155210603500532389679942660880655839921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (155210603500532389679942660880655839921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P04AtanP1 * (q11EdgeS004G029082P04AtanDown ^ 2)) = q11EdgeS004G029082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04AtanDown ^ 2) 1 q11EdgeS004G029082P04AtanP1 q11EdgeS004G029082P04AtanP2 q11EdgeS004G029082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_82c6a567c3723d89 : q11EdgeS004G029082P04AtanP3 = N3.frac (1933668762010432269501315118000431471001677444002010276969) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanP3_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082P04AtanP3 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP3 = N3.frac (1933668762010432269501315118000431471001677444002010276969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_82c6a567c3723d89
  have hBridge2 : q11EdgeS004G029082P04AtanP2 = N3.frac (155210603500532389679942660880655839921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_7fccb8c5d96156ae
  have hBridge3 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge10 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (155210603500532389679942660880655839921 : Int) * (12458354767004044089 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (1933668762010432269501315118000431471001677444002010276969 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04AtanP2 * (q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (1933668762010432269501315118000431471001677444002010276969) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1933668762010432269501315118000431471001677444002010276969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (1933668762010432269501315118000431471001677444002010276969 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P04AtanP2 * (q11EdgeS004G029082P04AtanDown ^ 2)) = q11EdgeS004G029082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04AtanDown ^ 2) 2 q11EdgeS004G029082P04AtanP2 q11EdgeS004G029082P04AtanP3 q11EdgeS004G029082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2abe7e84eaa342f : q11EdgeS004G029082P04AtanP4 = N3.frac (24090331438999477297042427920136178228764809696385951994392568106961977286241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanP4_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082P04AtanP4 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP4 = N3.frac (24090331438999477297042427920136178228764809696385951994392568106961977286241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2abe7e84eaa342f
  have hBridge2 : q11EdgeS004G029082P04AtanP3 = N3.frac (1933668762010432269501315118000431471001677444002010276969) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_82c6a567c3723d89
  have hBridge3 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge10 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1933668762010432269501315118000431471001677444002010276969 : Int) * (12458354767004044089 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (24090331438999477297042427920136178228764809696385951994392568106961977286241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04AtanP3 * (q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (24090331438999477297042427920136178228764809696385951994392568106961977286241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24090331438999477297042427920136178228764809696385951994392568106961977286241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (24090331438999477297042427920136178228764809696385951994392568106961977286241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P04AtanP3 * (q11EdgeS004G029082P04AtanDown ^ 2)) = q11EdgeS004G029082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04AtanDown ^ 2) 3 q11EdgeS004G029082P04AtanP3 q11EdgeS004G029082P04AtanP4 q11EdgeS004G029082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bfbb4d3e7630a357 : q11EdgeS004G029082P04AtanP5 = N3.frac (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanP5_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082P04AtanP5 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP5 = N3.frac (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bfbb4d3e7630a357
  have hBridge2 : q11EdgeS004G029082P04AtanP4 = N3.frac (24090331438999477297042427920136178228764809696385951994392568106961977286241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_f2abe7e84eaa342f
  have hBridge3 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge10 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24090331438999477297042427920136178228764809696385951994392568106961977286241 : Int) * (12458354767004044089 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04AtanP4 * (q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P04AtanP4 * (q11EdgeS004G029082P04AtanDown ^ 2)) = q11EdgeS004G029082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04AtanDown ^ 2) 4 q11EdgeS004G029082P04AtanP4 q11EdgeS004G029082P04AtanP5 q11EdgeS004G029082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f440f14b469ee62d : q11EdgeS004G029082P04AtanP6 = N3.frac (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanP6_exact : (q11EdgeS004G029082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082P04AtanP6 := by
  have hBridge1 : q11EdgeS004G029082P04AtanP6 = N3.frac (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f440f14b469ee62d
  have hBridge2 : q11EdgeS004G029082P04AtanP5 = N3.frac (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bfbb4d3e7630a357
  have hBridge3 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (3529639467 : Int) * (3529639467 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (12458354767004044089 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082P04AtanDown ^ 2) = (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanDown) := pow_two q11EdgeS004G029082P04AtanDown
  have hBridge10 : (q11EdgeS004G029082P04AtanDown ^ 2) = N3.frac (12458354767004044089) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (300125895521766531138495618837225170340778798999694734951654055912956966658149401616608537079449 : Int) * (12458354767004044089 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082P04AtanP5 * (q11EdgeS004G029082P04AtanDown ^ 2)) = N3.frac (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082P04AtanP5 * (q11EdgeS004G029082P04AtanDown ^ 2)) = q11EdgeS004G029082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082P04AtanDown ^ 2) 5 q11EdgeS004G029082P04AtanP5 q11EdgeS004G029082P04AtanP6 q11EdgeS004G029082P04AtanP5_exact hBridge19
def q11EdgeS004G029082P04AtanSeries : QI := ⟨((802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997 : Rat) / (5005 * 2 ^ 481)), ((802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747 : Rat) / (5005 * 2 ^ 481))⟩
def q11EdgeS004G029082P04AtanShifted : QI := ⟨((1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877 : Rat) / (477313995361328125 * 2 ^ 481)), ((1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G029082P04AtanPositive : QI := ⟨((2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877 : Rat) / (477313995361328125 * 2 ^ 481)), ((2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483 : Rat) / (477313995361328125 * 2 ^ 481))⟩
def q11EdgeS004G029082P04AtanValue : QI := ⟨((991340964215 : Rat) / 1099511627776), ((991340964217 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_3bf4bae7b33ddc6e : q11EdgeS004G029082P04AtanSeries.lo = N3.frac (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_37310cb32347837a : q11EdgeS004G029082P04AtanSeries.hi = N3.frac (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747) (((5005 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanSeries_exact : atser q11EdgeS004G029082P04AtanRatio = q11EdgeS004G029082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082P04AtanRatio q11EdgeS004G029082P04AtanDown q11EdgeS004G029082P04AtanUp q11EdgeS004G029082P04AtanH0 q11EdgeS004G029082P04AtanP6 q11EdgeS004G029082P04AtanSeries
    q11EdgeS004G029082P04AtanDown_exact q11EdgeS004G029082P04AtanUp_exact q11EdgeS004G029082P04AtanH0_exact q11EdgeS004G029082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P04AtanDown = N3.frac (3529639467) (137438953472) := rfl
  have hBridge5 : q11EdgeS004G029082P04AtanUp = N3.frac (28237115737) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082P04AtanH0 = N3.frac (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253) (((385 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_54af98e33829d3d8
  have hBridge7 : q11EdgeS004G029082P04AtanP6 = N3.frac (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_f440f14b469ee62d
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (3529639467 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3529639467 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS004G029082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (3529639467 : Int) * (925685954700168887896127024787163811719434652813686181330848643648141425545889314525235651060527839304114906751253 : Int) * (((385 * 2 ^ 407 : Nat) : Int) : Int) = (3267337679757290258283668543134060664839073681498629343377881957223898836804412944161848121458679467460037790372247340502151 : Int) * 137438953472 * ((385 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanH0) = N3.frac (3267337679757290258283668543134060664839073681498629343377881957223898836804412944161848121458679467460037790372247340502151) (((385 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (3529639467 : Int) * (3739074881174957751303025555438504545576116380112280002522208698499047862330738631254808063052084015685492091826961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) = N3.frac (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) / (13 : Rat)) = N3.frac (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((3267337679757290258283668543134060664839073681498629343377881957223898836804412944161848121458679467460037790372247340502151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanH0) - ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) / (13 : Rat))) = N3.frac (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((3267337679757290258283668543134060664839073681498629343377881957223898836804412944161848121458679467460037790372247340502151 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (13197586270663466211056729676985342135524360627829477388257247366232942996804557680138530272858460218363359946628829680269787 : Int) * ((385 * 2 ^ 407 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (802337429249350903255939985875204517080966035135798446598137934175296250374076011662490934233464527803031657584916256874244289877772324108722192987 : Int) * ((385 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanH0) + ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) / (13 : Rat))) = N3.frac (802337429249350903255939985875204517080966035135798446598137934175296250374076011662490934233464527803031657584916256874244289877772324108722192987) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((28237115737 : Int) * 137438953472 - (3529639467 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS004G029082P04AtanUp - q11EdgeS004G029082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((802337429249350903255939985875204517080966035135798446598137934175296250374076011662490934233464527803031657584916256874244289877772324108722192987 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 481 : Nat) : Int)) * (((5005 * 2 ^ 481 : Nat) : Int) : Int) = (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanH0) + ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P04AtanUp - q11EdgeS004G029082P04AtanDown)) = N3.frac (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747) (((5005 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS004G029082P04AtanSeries.lo = N3.frac (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3bf4bae7b33ddc6e
  have hBridge52 : q11EdgeS004G029082P04AtanSeries.hi = N3.frac (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_37310cb32347837a
  have hInt53 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanH0) - ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) / (13 : Rat))) = q11EdgeS004G029082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) = (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanH0) + ((q11EdgeS004G029082P04AtanDown * q11EdgeS004G029082P04AtanP6) / (13 : Rat))) + (q11EdgeS004G029082P04AtanUp - q11EdgeS004G029082P04AtanDown)) = q11EdgeS004G029082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8959685f8dd26565 : q11EdgeS004G029082P04AtanShifted.lo = N3.frac (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_ac2d5b9632b5e708 : q11EdgeS004G029082P04AtanShifted.hi = N3.frac (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanShifted_exact : atanS q11EdgeS004G029082P04AtanReduced = q11EdgeS004G029082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082P04AtanReduced q11EdgeS004G029082P04AtanRatio q11EdgeS004G029082P04AtanIndex q11EdgeS004G029082P04AtanSeries q11EdgeS004G029082P04AtanShifted
    q11EdgeS004G029082P04AtanIndex_exact q11EdgeS004G029082P04AtanRatio_exact q11EdgeS004G029082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082P04AtanSeries.lo = N3.frac (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_3bf4bae7b33ddc6e
  have hBridge9 : q11EdgeS004G029082P04AtanSeries.hi = N3.frac (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747) (((5005 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_37310cb32347837a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt12 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt13 : ((643501108793284386802 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (802337429249350903245777844446793648098452353284519733153784176491867552785117931190491568125925018389324989274815242506104502718868125254914456997 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS004G029082P04AtanSeries.lo) = N3.frac (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((5005 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt17 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt18 : ((643501108793284386803 : Int) * ((5005 * 2 ^ 481 : Nat) : Int) + (802337429277771433061404927181449561287836837436110751365638144266771706990475227576612470219773795059456553253913260160489307225876548180216070747 : Int) * 1000000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603 : Int) * 1000000000000000000000 * ((5005 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS004G029082P04AtanSeries.hi) = N3.frac (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082P04AtanShifted.lo = N3.frac (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8959685f8dd26565
  have hBridge21 : q11EdgeS004G029082P04AtanShifted.hi = N3.frac (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac2d5b9632b5e708
  have hInt22 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt23 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt24 : (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS004G029082P04AtanSeries.lo) = q11EdgeS004G029082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt27 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt28 : (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS004G029082P04AtanSeries.hi) = q11EdgeS004G029082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_155cf10ae5899318 : q11EdgeS004G029082P04AtanPositive.lo = N3.frac (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_707ee447d5944831 : q11EdgeS004G029082P04AtanPositive.hi = N3.frac (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS004G029082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082P04AtanPositive_exact : atanP q11EdgeS004G029082P04AtanMagnitude = q11EdgeS004G029082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082P04AtanMagnitude q11EdgeS004G029082P04AtanReduced q11EdgeS004G029082P04AtanShifted q11EdgeS004G029082P04AtanPositive
    q11EdgeS004G029082P04AtanReduced_exact q11EdgeS004G029082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P04AtanMagnitude = N3.frac (448503908733316673171) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (1 : Int) * 354728662912500000000 < (448503908733316673171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93775245820816673170 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082P04AtanShifted.lo = N3.frac (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8959685f8dd26565
  have hBridge24 : q11EdgeS004G029082P04AtanShifted.hi = N3.frac (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_ac2d5b9632b5e708
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt32 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt33 : ((157079632679489661923 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1994220013698051879831000133832147437879544695339648059352073259902618898763248928712107893225983200738551056033206501047298670320035595324310368737505819351434603 : Int) * 100000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877 : Int) * 100000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P04AtanShifted.hi) = N3.frac (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt42 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt43 : ((314159265358979323847 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) - (1994220013695341486893637864838453228263311415880474798383636309678411925169970286291151198317895028729317979167937453092196257897136949616180004511493620356233877 : Int) * 200000000000000000000) * (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) = (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483 : Int) * 200000000000000000000 * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P04AtanShifted.lo) = N3.frac (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082P04AtanPositive.lo = N3.frac (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_155cf10ae5899318
  have hBridge46 : q11EdgeS004G029082P04AtanPositive.hi = N3.frac (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_707ee447d5944831
  have hInt47 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt48 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt49 : (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082P04AtanShifted.hi) = q11EdgeS004G029082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt52 : (((477313995361328125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt53 : (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) = (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082P04AtanShifted.lo) = q11EdgeS004G029082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082P04AtanValue_exact : atanI q11EdgeS004G029082P04AtanArgument = q11EdgeS004G029082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082P04AtanArgument q11EdgeS004G029082P04AtanMagnitude q11EdgeS004G029082P04AtanPositive q11EdgeS004G029082P04AtanValue
    q11EdgeS004G029082P04AtanMagnitude_exact q11EdgeS004G029082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P04AtanArgument = N3.frac (448503908733316673171) (354728662912500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (354728662912500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 354728662912499999999 rfl
  have hInt7 : (0 : Int) * 354728662912500000000 ≤ (448503908733316673171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448503908733316673171 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082P04AtanPositive.lo = N3.frac (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_155cf10ae5899318
  have hBridge10 : q11EdgeS004G029082P04AtanPositive.hi = N3.frac (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483) (((477313995361328125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_707ee447d5944831
  have hInt11 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt12 : (991340964215 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) ≤ (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1198713103048011689146494008199483355339906172201480801256428850564664856150438370378004011871100549389378027477300976562845432616774782451897645628187884023447552 rfl
  have hInt13 : (2686923544012278853407145404597644949033744358306453873452396882734911171786972960593667418404788862084254421043009460799325617192199463441341036393910815282313877 : Int) * 1099511627776 < ((991340964215 : Int)+1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1781395443081508940367226339226892483945321356187149228431467989135077566486152001460018610396198590712042144310464554517728053382301654155078354371812115976552447 rfl
  have hBridge14 : (rdn q11EdgeS004G029082P04AtanPositive.lo) = N3.frac (991340964215) 1099511627776 := root129_rdn_cert (991340964215 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((477313995361328125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 477313995361328125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 477313995361328124)
  have hInt16 : ((991340964217 : Int)-1) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) < (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1198713123773573441214457614919527320575109503277301511456968976505243631836538683142414250798709066892006519534180947426484140831163682611509316306479020725239807 rfl
  have hInt17 : (2686923544014989246359408216321986761797546239502759013617259970601061295528691087213122825426059985952677611019615004454935130474036936804874268049918396460549483 : Int) * 1099511627776 ≤ (991340964217 : Int) * ((477313995361328125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1781395422355947188299262732506848518710118025111328518230927863194498790800051688695608371468590073209413652253584583654089345167912753995466683693520979274760192 rfl
  have hBridge18 : (rup q11EdgeS004G029082P04AtanPositive.hi) = N3.frac (991340964217) 1099511627776 := root129_rup_cert (991340964217 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082P04AtanValue.lo = N3.frac (991340964215) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082P04AtanValue.hi = N3.frac (991340964217) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (991340964215 : Int) * 1099511627776 = (991340964215 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082P04AtanPositive.lo) = q11EdgeS004G029082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (991340964217 : Int) * 1099511627776 = (991340964217 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082P04AtanPositive.hi) = q11EdgeS004G029082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082P04 : EV := ⟨⟨((30920312811 : Rat) / 274877906944), ((7730078203 : Rat) / 68719476736)⟩, ⟨((845590662737 : Rat) / 2199023255552), ((845590662739 : Rat) / 2199023255552)⟩, ⟨((991340964215 : Rat) / 1099511627776), ((991340964217 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082P04AtU_exact : edge q11EdgeS004G029082P04U q11EdgeS004G029082Y = q11EdgeS004G029082P04 := by
  refine q11Edge082_exact q11EdgeS004G029082P04U q11EdgeS004G029082Y q11EdgeS004G029082P04LogArgument q11EdgeS004G029082P04AtanArgument q11EdgeS004G029082P04LogValue q11EdgeS004G029082P04AtanValue q11EdgeS004G029082P04
    q11EdgeS004G029082P04LogArgument_exact q11EdgeS004G029082P04AtanArgument_exact q11EdgeS004G029082P04LogValue_exact q11EdgeS004G029082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082P04U = N3.frac (448503908733316673171) (389284149374231645000) := rfl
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
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (448503908733316673171 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 448503908733316673171 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082P04LogValue.lo = N3.frac (845590662737) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082P04LogValue.hi = N3.frac (845590662739) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (845590662737 : Int) * (2199023255552 : Int) = (845590662737 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) = N3.frac (845590662737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (845590662739 : Int) * (2199023255552 : Int) = (845590662739 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) = N3.frac (845590662739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082P04AtanValue.lo = N3.frac (991340964215) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082P04AtanValue.hi = N3.frac (991340964217) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((845590662737 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1353432592815 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) - (1 : Rat)) = N3.frac (-1353432592815) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (448503908733316673171 : Int) * (-1353432592815 : Int) * (171208979498342787113296068608000 : Int) = (-121403961616918981468859295573273 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) - (1 : Rat))) = N3.frac (-121403961616918981468859295573273) (171208979498342787113296068608000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (991340964215 : Int) * (2675140304661606048645251072 : Int) = (2197856592039846626101171875 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.lo) = N3.frac (2197856592039846626101171875) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (171208979498342787113296068608000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-121403961616918981468859295573273 : Int) * 2675140304661606048645251072 + (2197856592039846626101171875 : Int) * 171208979498342787113296068608000) * (171208979498342787113296068608000 : Int) = (19258860273631202601615704426727 : Int) * 171208979498342787113296068608000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.lo)) = N3.frac (19258860273631202601615704426727) (171208979498342787113296068608000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((845590662739 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1353432592813 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1353432592813) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (448503908733316673171 : Int) * (-1353432592813 : Int) * (856044897491713935566480343040000 : Int) = (-607019808083697899526829844520023 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) - (1 : Rat))) = N3.frac (-607019808083697899526829844520023) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (991340964217 : Int) * (2675140304661606048645251072 : Int) = (2197856592044280734387578125 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.hi) = N3.frac (2197856592044280734387578125) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-607019808083697899526829844520023 : Int) * 2675140304661606048645251072 + (2197856592044280734387578125 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (96294301370471935477195155479977 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.hi)) = N3.frac (96294301370471935477195155479977) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (171208979498342787113296068608000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (123681251244 : Int) * 171208979498342787113296068608000 ≤ (19258860273631202601615704426727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7405008212152667371983341617152 rfl
  have hInt80 : (19258860273631202601615704426727 : Int) * 1099511627776 < ((123681251244 : Int)+1) * 171208979498342787113296068608000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 163803971286190119741312726990847 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.lo))) = N3.frac (123681251244) 1099511627776 := root129_rdn_cert (123681251244 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((123681251248 : Int)-1) * 856044897491713935566480343040000 < (96294301370471935477195155479977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15274032407064149593930074161151 rfl
  have hInt84 : (96294301370471935477195155479977 : Int) * 1099511627776 ≤ (123681251248 : Int) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 840770865084649785972550268878848 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.hi))) = N3.frac (123681251248) 1099511627776 := root129_rup_cert (123681251248 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082P04.g.lo = N3.frac (30920312811) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (123681251244 : Int) * 274877906944 = (30920312811 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.lo))) = q11EdgeS004G029082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082P04.g.hi = N3.frac (7730078203) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (123681251248 : Int) * 68719476736 = (7730078203 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082P04AtanValue.hi))) = q11EdgeS004G029082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082P04.l.lo = N3.frac (845590662737) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (845590662737 : Int) * 2199023255552 = (845590662737 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.lo) = q11EdgeS004G029082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082P04.l.hi = N3.frac (845590662739) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (845590662739 : Int) * 2199023255552 = (845590662739 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082P04LogValue.hi) = q11EdgeS004G029082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082P04.a.lo = N3.frac (991340964215) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (991340964215 : Int) * 1099511627776 = (991340964215 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082P04AtanValue.lo = q11EdgeS004G029082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082P04.a.hi = N3.frac (991340964217) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (991340964217 : Int) * 1099511627776 = (991340964217 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082P04AtanValue.hi = q11EdgeS004G029082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082P04_exact : edge (q11EdgeS004G029082X - pinnedEdge 4) q11EdgeS004G029082Y = q11EdgeS004G029082P04 := by
  rw [q11EdgeS004G029082P04U_exact]
  exact q11EdgeS004G029082P04AtU_exact

end Li2Lean.P0.Q11Data
end
