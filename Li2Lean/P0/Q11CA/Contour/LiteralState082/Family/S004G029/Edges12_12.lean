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
def q11EdgeS004G029082F03U : Rat := ((2102961543573801164421 : Rat) / 389284149374231645000)
def q11EdgeS004G029082F03LogArgument : Rat := ((4548279678041994466523869749496895476265241 : Rat) / 151542148954019096045439534119406025000000)
def q11EdgeS004G029082F03AtanArgument : Rat := ((700987181191267054807 : Rat) / 118242887637500000000)
theorem q11EdgeS004G029082F03U_exact : q11EdgeS004G029082X + frequencyEdge 3 = q11EdgeS004G029082F03U := by
  have hBridge1 : q11EdgeS004G029082X = N3.frac (740467020763990406921) (389284149374231645000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((740467020763990406921 : Int) * 2 + (7 : Int) * 389284149374231645000) * (389284149374231645000 : Int) = (2102961543573801164421 : Int) * 389284149374231645000 * 2 := rfl
  have hBridge7 : (q11EdgeS004G029082X + frequencyEdge 3) = N3.frac (2102961543573801164421) (389284149374231645000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G029082F03U = N3.frac (2102961543573801164421) (389284149374231645000) := rfl
  have hInt9 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2102961543573801164421 : Int) * 389284149374231645000 = (2102961543573801164421 : Int) * 389284149374231645000 := rfl
  have hBridge12 : (q11EdgeS004G029082X + frequencyEdge 3) = q11EdgeS004G029082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G029082F03LogArgument_exact : q11EdgeS004G029082F03U ^ 2 + q11EdgeS004G029082Y ^ 2 = q11EdgeS004G029082F03LogArgument := by
  have hBridge1 : q11EdgeS004G029082F03U = N3.frac (2102961543573801164421) (389284149374231645000) := rfl
  have hInt2 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2102961543573801164421 : Int) * (2102961543573801164421 : Int) * (151542148954019096045439534119406025000000 : Int) = (4422447253750304413541213499496895476265241 : Int) * 389284149374231645000 * 389284149374231645000 := rfl
  have hBridge6 : (q11EdgeS004G029082F03U * q11EdgeS004G029082F03U) = N3.frac (4422447253750304413541213499496895476265241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03U ^ 2) = (q11EdgeS004G029082F03U * q11EdgeS004G029082F03U) := pow_two q11EdgeS004G029082F03U
  have hBridge8 : (q11EdgeS004G029082F03U ^ 2) = N3.frac (4422447253750304413541213499496895476265241) (151542148954019096045439534119406025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4422447253750304413541213499496895476265241 : Int) * 6061685958160763841817581364776241 + (5033296971667602119306250000000000 : Int) * 151542148954019096045439534119406025000000) * (151542148954019096045439534119406025000000 : Int) = (4548279678041994466523869749496895476265241 : Int) * 151542148954019096045439534119406025000000 * 6061685958160763841817581364776241 := rfl
  have hBridge21 : ((q11EdgeS004G029082F03U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = N3.frac (4548279678041994466523869749496895476265241) (151542148954019096045439534119406025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G029082F03LogArgument = N3.frac (4548279678041994466523869749496895476265241) (151542148954019096045439534119406025000000) := rfl
  have hInt23 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4548279678041994466523869749496895476265241 : Int) * 151542148954019096045439534119406025000000 = (4548279678041994466523869749496895476265241 : Int) * 151542148954019096045439534119406025000000 := rfl
  have hBridge26 : ((q11EdgeS004G029082F03U ^ 2) + (q11EdgeS004G029082Y ^ 2)) = q11EdgeS004G029082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G029082F03AtanArgument_exact : q11EdgeS004G029082F03U / q11EdgeS004G029082Y = q11EdgeS004G029082F03AtanArgument := by
  have hBridge1 : q11EdgeS004G029082F03U = N3.frac (2102961543573801164421) (389284149374231645000) := rfl
  have hBridge2 : q11EdgeS004G029082Y = N3.frac (70945732582500000) (77856829874846329) := rfl
  have hInt3 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (70945732582500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2102961543573801164421 : Int) * 77856829874846329 * (118242887637500000000 : Int) = (700987181191267054807 : Int) * 389284149374231645000 * (70945732582500000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G029082F03U / q11EdgeS004G029082Y) = N3.frac (700987181191267054807) (118242887637500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G029082F03AtanArgument = N3.frac (700987181191267054807) (118242887637500000000) := rfl
  have hInt10 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (700987181191267054807 : Int) * 118242887637500000000 = (700987181191267054807 : Int) * 118242887637500000000 := rfl
  have hBridge13 : (q11EdgeS004G029082F03U / q11EdgeS004G029082Y) = q11EdgeS004G029082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G029082F03LogK : Int := 5
def q11EdgeS004G029082F03LogDown : Rat := ((1031249067277 : Rat) / 1099511627776)
def q11EdgeS004G029082F03LogUp : Rat := ((515624533639 : Rat) / 549755813888)
def q11EdgeS004G029082F03LogY : Rat := ((-68262560499 : Rat) / 2130760695053)
theorem q11EdgeS004G029082F03LogK_exact : logRed q11EdgeS004G029082F03LogArgument = q11EdgeS004G029082F03LogK := by
  have hBridge1 : q11EdgeS004G029082F03LogArgument = N3.frac (4548279678041994466523869749496895476265241) (151542148954019096045439534119406025000000) := rfl
  have hInt2 : (151542148954019096045439534119406025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (38095849446577375576171489764068381528361 : Int) * 4548279678041994466523869749496895476265241 + (-1143382082487090641562442474922546732540312 : Int) * 151542148954019096045439534119406025000000 = 1 := rfl
  have hBridge4 : q11EdgeS004G029082F03LogArgument.num = (4548279678041994466523869749496895476265241 : Int) ∧ q11EdgeS004G029082F03LogArgument.den = (151542148954019096045439534119406025000000 : Nat) := N3.canonical hInt2 (38095849446577375576171489764068381528361) (-1143382082487090641562442474922546732540312) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4548279678041994466523869749496895476265241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4548279678041994466523869749496895476265241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4548279678041994466523869749496895476265241 = 141 := N3.log2 hInt5 hInt6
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
  have hInt21 : (4548279678041994466523869749496895476265241 : Int) * 1 * (4849348766528611073454065091820992800000000 : Int) = (4548279678041994466523869749496895476265241 : Int) * 151542148954019096045439534119406025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS004G029082F03LogArgument / pow2z (5 : Int)) = N3.frac (4548279678041994466523869749496895476265241) (4849348766528611073454065091820992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (4548279678041994466523869749496895476265241 : Int) * 3 ≤ (4 : Int) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5752556031988460894244651118793284771204277 rfl
  have hBridge42 : (q11EdgeS004G029082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (4849348766528611073454065091820992800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4849348766528611073454065091820992799999999 rfl
  have hInt45 : (2 : Int) * 4849348766528611073454065091820992800000000 ≤ (4548279678041994466523869749496895476265241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3946141501068761252663479064848700828795723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS004G029082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := rfl
  have he : (Nat.log2 q11EdgeS004G029082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G029082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4548279678041994466523869749496895476265241 : Int) - (Nat.log2 151542148954019096045439534119406025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS004G029082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS004G029082F03LogDown_exact : rdn (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK) = q11EdgeS004G029082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogArgument = N3.frac (4548279678041994466523869749496895476265241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4849348766528611073454065091820992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4548279678041994466523869749496895476265241 : Int) * 1 * (4849348766528611073454065091820992800000000 : Int) = (4548279678041994466523869749496895476265241 : Int) * 151542148954019096045439534119406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK) = N3.frac (4548279678041994466523869749496895476265241) (4849348766528611073454065091820992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4849348766528611073454065091820992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1031249067277 : Int) * 4849348766528611073454065091820992800000000 ≤ (4548279678041994466523869749496895476265241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953933739446407983492715718793299438934016 rfl
  have hInt18 : (4548279678041994466523869749496895476265241 : Int) * 1099511627776 < ((1031249067277 : Int)+1) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3895415027082203089961349373027693361065983 rfl
  have hBridge19 : (rdn (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK)) = N3.frac (1031249067277) 1099511627776 := root129_rdn_cert (1031249067277 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F03LogDown = N3.frac (1031249067277) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1031249067277 : Int) * 1099511627776 = (1031249067277 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK)) = q11EdgeS004G029082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F03LogUp_exact : rup (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK) = q11EdgeS004G029082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G029082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS004G029082F03LogK]
  have hBridge8 : pow2z q11EdgeS004G029082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogArgument = N3.frac (4548279678041994466523869749496895476265241) (151542148954019096045439534119406025000000) := rfl
  have hInt10 : (151542148954019096045439534119406025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4849348766528611073454065091820992800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4548279678041994466523869749496895476265241 : Int) * 1 * (4849348766528611073454065091820992800000000 : Int) = (4548279678041994466523869749496895476265241 : Int) * 151542148954019096045439534119406025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK) = N3.frac (4548279678041994466523869749496895476265241) (4849348766528611073454065091820992800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4849348766528611073454065091820992800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1031249067278 : Int)-1) * 4849348766528611073454065091820992800000000 < (4548279678041994466523869749496895476265241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953933739446407983492715718793299438934015 rfl
  have hInt18 : (4548279678041994466523869749496895476265241 : Int) * 1099511627776 ≤ (1031249067278 : Int) * 4849348766528611073454065091820992800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3895415027082203089961349373027693361065984 rfl
  have hBridge19 : (rup (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK)) = N3.frac (1031249067278) 1099511627776 := root129_rup_cert (1031249067278 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G029082F03LogUp = N3.frac (515624533639) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1031249067278 : Int) * 549755813888 = (515624533639 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G029082F03LogArgument / pow2z q11EdgeS004G029082F03LogK)) = q11EdgeS004G029082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G029082F03LogY_exact : logCoordinate q11EdgeS004G029082F03LogDown = q11EdgeS004G029082F03LogY := by
  have hBridge1 : q11EdgeS004G029082F03LogDown = N3.frac (1031249067277) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1031249067277 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-68262560499 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G029082F03LogDown - (1 : Rat)) = N3.frac (-68262560499) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1031249067277 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2130760695053 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G029082F03LogDown + (1 : Rat)) = N3.frac (2130760695053) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-68262560499 : Int) * 1099511627776 * (2130760695053 : Int) = (-68262560499 : Int) * 1099511627776 * (2130760695053 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G029082F03LogDown - (1 : Rat)) / (q11EdgeS004G029082F03LogDown + (1 : Rat))) = N3.frac (-68262560499) (2130760695053) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G029082F03LogDown = ((q11EdgeS004G029082F03LogDown - (1 : Rat)) / (q11EdgeS004G029082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G029082F03LogDown = N3.frac (-68262560499) (2130760695053) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt23 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-68262560499 : Int) * 2130760695053 = (-68262560499 : Int) * 2130760695053 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G029082F03LogDown = q11EdgeS004G029082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G029082F03LogH0 : Rat := ((106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524 : Rat) / 106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695)
def q11EdgeS004G029082F03LogH1 : Rat := ((23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487 : Rat) / 70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565)
def q11EdgeS004G029082F03LogH2 : Rat := ((1030194600500605694576461368335358586022315521929823937278285507571282416544 : Rat) / 5147196538505419721837560078626528130536870965448331186191238748845384412095)
def q11EdgeS004G029082F03LogH3 : Rat := ((226922850962303683731965100577173040540540274772775 : Rat) / 1587191880684540456310844762587475045643335328187037)
def q11EdgeS004G029082F03LogH4 : Rat := ((49983490529903096961561908 : Rat) / 449473972818691622208608091)
def q11EdgeS004G029082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F03LogP1 : Rat := ((4659777165879635129001 : Rat) / 4540141139582743658672809)
def q11EdgeS004G029082F03LogP2 : Rat := ((21713523235653244601075136084502605911258001 : Rat) / 20612881567331694237803178734902273320043315950481)
def q11EdgeS004G029082F03LogP3 : Rat := ((101180179764293880862709506313003687521259129271017261867828387001 : Rat) / 93585391609189449487955637793209602373397653917242385203477068160825171129)
def q11EdgeS004G029082F03LogP4 : Rat := ((471477091305253348872593275212102327428386765181420801278792170119647653576354386516001 : Rat) / 424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361)
def q11EdgeS004G029082F03LogP5 : Rat := ((2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001 : Rat) / 1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049)
def q11EdgeS004G029082F03LogP6 : Rat := ((10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001 : Rat) / 8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641)
theorem q11EdgeS004G029082F03LogH6_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 6 0 = q11EdgeS004G029082F03LogH6 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G029082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G029082F03LogH5_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 5 1 = q11EdgeS004G029082F03LogH5 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4659777165879635129001 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4540141139582743658672809 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH6)) = q11EdgeS004G029082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 5 0 q11EdgeS004G029082F03LogH6 q11EdgeS004G029082F03LogH5 q11EdgeS004G029082F03LogH6_exact hBridge32
theorem q11EdgeS004G029082F03LogH4_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 4 2 = q11EdgeS004G029082F03LogH4 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH4 = N3.frac (49983490529903096961561908) (449473972818691622208608091) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49941552535410180245400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4659777165879635129001 : Int) * (1 : Int) * (49941552535410180245400899 : Int) = (4659777165879635129001 : Int) * 4540141139582743658672809 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH5) = N3.frac (4659777165879635129001) (49941552535410180245400899) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49941552535410180245400899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (449473972818691622208608091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49941552535410180245400899 + (4659777165879635129001 : Int) * 9) * (449473972818691622208608091 : Int) = (49983490529903096961561908 : Int) * 9 * 49941552535410180245400899 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH5)) = N3.frac (49983490529903096961561908) (449473972818691622208608091) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (449473972818691622208608091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (449473972818691622208608091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (49983490529903096961561908 : Int) * 449473972818691622208608091 = (49983490529903096961561908 : Int) * 449473972818691622208608091 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH5)) = q11EdgeS004G029082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 4 1 q11EdgeS004G029082F03LogH5 q11EdgeS004G029082F03LogH4 q11EdgeS004G029082F03LogH5_exact hBridge32
theorem q11EdgeS004G029082F03LogH3_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 3 3 = q11EdgeS004G029082F03LogH3 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH3 = N3.frac (226922850962303683731965100577173040540540274772775) (1587191880684540456310844762587475045643335328187037) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F03LogH4 = N3.frac (49983490529903096961561908) (449473972818691622208608091) := rfl
  have hInt19 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (449473972818691622208608091 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (226741697240648636615834966083925006520476475455291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4659777165879635129001 : Int) * (49983490529903096961561908 : Int) * (226741697240648636615834966083925006520476475455291 : Int) = (25879103093578159447162070464004860009114188212 : Int) * 4540141139582743658672809 * 449473972818691622208608091 := rfl
  have hBridge23 : ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH4) = N3.frac (25879103093578159447162070464004860009114188212) (226741697240648636615834966083925006520476475455291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226741697240648636615834966083925006520476475455291 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1587191880684540456310844762587475045643335328187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 226741697240648636615834966083925006520476475455291 + (25879103093578159447162070464004860009114188212 : Int) * 7) * (1587191880684540456310844762587475045643335328187037 : Int) = (226922850962303683731965100577173040540540274772775 : Int) * 7 * 226741697240648636615834966083925006520476475455291 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH4)) = N3.frac (226922850962303683731965100577173040540540274772775) (1587191880684540456310844762587475045643335328187037) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1587191880684540456310844762587475045643335328187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1587191880684540456310844762587475045643335328187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (226922850962303683731965100577173040540540274772775 : Int) * 1587191880684540456310844762587475045643335328187037 = (226922850962303683731965100577173040540540274772775 : Int) * 1587191880684540456310844762587475045643335328187037 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH4)) = q11EdgeS004G029082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 3 2 q11EdgeS004G029082F03LogH4 q11EdgeS004G029082F03LogH3 q11EdgeS004G029082F03LogH4_exact hBridge32
theorem q11EdgeS004G029082F03LogH2_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 2 4 = q11EdgeS004G029082F03LogH2 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH2 = N3.frac (1030194600500605694576461368335358586022315521929823937278285507571282416544) (5147196538505419721837560078626528130536870965448331186191238748845384412095) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F03LogH3 = N3.frac (226922850962303683731965100577173040540540274772775) (1587191880684540456310844762587475045643335328187037) := rfl
  have hInt19 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1587191880684540456310844762587475045643335328187037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1029439307701083944367512015725305626107374193089666237238247749769076882419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4659777165879635129001 : Int) * (226922850962303683731965100577173040540540274772775 : Int) * (1029439307701083944367512015725305626107374193089666237238247749769076882419 : Int) = (151058559904350041789870522010591982988265768031540008007551560441106825 : Int) * 4540141139582743658672809 * 1587191880684540456310844762587475045643335328187037 := rfl
  have hBridge23 : ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH3) = N3.frac (151058559904350041789870522010591982988265768031540008007551560441106825) (1029439307701083944367512015725305626107374193089666237238247749769076882419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1029439307701083944367512015725305626107374193089666237238247749769076882419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5147196538505419721837560078626528130536870965448331186191238748845384412095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1029439307701083944367512015725305626107374193089666237238247749769076882419 + (151058559904350041789870522010591982988265768031540008007551560441106825 : Int) * 5) * (5147196538505419721837560078626528130536870965448331186191238748845384412095 : Int) = (1030194600500605694576461368335358586022315521929823937278285507571282416544 : Int) * 5 * 1029439307701083944367512015725305626107374193089666237238247749769076882419 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH3)) = N3.frac (1030194600500605694576461368335358586022315521929823937278285507571282416544) (5147196538505419721837560078626528130536870965448331186191238748845384412095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5147196538505419721837560078626528130536870965448331186191238748845384412095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5147196538505419721837560078626528130536870965448331186191238748845384412095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1030194600500605694576461368335358586022315521929823937278285507571282416544 : Int) * 5147196538505419721837560078626528130536870965448331186191238748845384412095 = (1030194600500605694576461368335358586022315521929823937278285507571282416544 : Int) * 5147196538505419721837560078626528130536870965448331186191238748845384412095 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH3)) = q11EdgeS004G029082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 2 3 q11EdgeS004G029082F03LogH3 q11EdgeS004G029082F03LogH2 q11EdgeS004G029082F03LogH3_exact hBridge32
theorem q11EdgeS004G029082F03LogH1_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 1 5 = q11EdgeS004G029082F03LogH1 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH1 = N3.frac (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487) (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F03LogH2 = N3.frac (1030194600500605694576461368335358586022315521929823937278285507571282416544) (5147196538505419721837560078626528130536870965448331186191238748845384412095) := rfl
  have hInt19 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5147196538505419721837560078626528130536870965448331186191238748845384412095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23368998757986349796333309485760630161834607604136209452581245507832706332725482416297333984427224855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4659777165879635129001 : Int) * (1030194600500605694576461368335358586022315521929823937278285507571282416544 : Int) * (23368998757986349796333309485760630161834607604136209452581245507832706332725482416297333984427224855 : Int) = (4800477275825215344563842980001158803027240175958982784997212382068098819666323188439684456592544 : Int) * 4540141139582743658672809 * 5147196538505419721837560078626528130536870965448331186191238748845384412095 := rfl
  have hBridge23 : ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH2) = N3.frac (4800477275825215344563842980001158803027240175958982784997212382068098819666323188439684456592544) (23368998757986349796333309485760630161834607604136209452581245507832706332725482416297333984427224855) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23368998757986349796333309485760630161834607604136209452581245507832706332725482416297333984427224855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23368998757986349796333309485760630161834607604136209452581245507832706332725482416297333984427224855 + (4800477275825215344563842980001158803027240175958982784997212382068098819666323188439684456592544 : Int) * 3) * (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 : Int) = (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487 : Int) * 3 * 23368998757986349796333309485760630161834607604136209452581245507832706332725482416297333984427224855 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH2)) = N3.frac (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487) (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487 : Int) * 70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 = (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487 : Int) * 70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH2)) = q11EdgeS004G029082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 1 4 q11EdgeS004G029082F03LogH2 q11EdgeS004G029082F03LogH1 q11EdgeS004G029082F03LogH2_exact hBridge32
theorem q11EdgeS004G029082F03LogH0_exact : hsum (q11EdgeS004G029082F03LogY ^ 2) 0 6 = q11EdgeS004G029082F03LogH0 := by
  have hBridge1 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt2 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge6 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge8 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G029082F03LogH0 = N3.frac (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524) (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G029082F03LogH1 = N3.frac (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487) (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565) := rfl
  have hInt19 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (4659777165879635129001 : Int) * (23383400189813825442367001014700633638243689324664086400936237144978910629184481385862653037797002487 : Int) * (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) = (36320478088373329880028889035667878255623501329398969577614924227158959641549560308312495270374977385647160055501120941829 : Int) * 4540141139582743658672809 * 70106996273959049388999928457281890485503822812408628357743736523498118998176447248892001953281674565 := rfl
  have hBridge23 : ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH1) = N3.frac (36320478088373329880028889035667878255623501329398969577614924227158959641549560308312495270374977385647160055501120941829) (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 + (36320478088373329880028889035667878255623501329398969577614924227158959641549560308312495270374977385647160055501120941829 : Int) * 1) * (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) = (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524 : Int) * 1 * 106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH1)) = N3.frac (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524) (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524 : Int) * 106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 = (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524 : Int) * 106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G029082F03LogY ^ 2) * q11EdgeS004G029082F03LogH1)) = q11EdgeS004G029082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 0 5 q11EdgeS004G029082F03LogH1 q11EdgeS004G029082F03LogH0 q11EdgeS004G029082F03LogH1_exact hBridge32
theorem q11EdgeS004G029082F03LogP0_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F03LogP0 := by
  have hBridge1 : q11EdgeS004G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G029082F03LogP1_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F03LogP1 := by
  have hBridge1 : q11EdgeS004G029082F03LogP1 = N3.frac (4659777165879635129001) (4540141139582743658672809) := rfl
  have hBridge2 : q11EdgeS004G029082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt4 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge8 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge10 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (4659777165879635129001 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 1 * 4540141139582743658672809 := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogP0 * (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4659777165879635129001 : Int) * 4540141139582743658672809 = (4659777165879635129001 : Int) * 4540141139582743658672809 := rfl
  have hBridge19 : (q11EdgeS004G029082F03LogP0 * (q11EdgeS004G029082F03LogY ^ 2)) = q11EdgeS004G029082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 0 q11EdgeS004G029082F03LogP0 q11EdgeS004G029082F03LogP1 q11EdgeS004G029082F03LogP0_exact hBridge19
theorem q11EdgeS004G029082F03LogP2_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F03LogP2 := by
  have hBridge1 : q11EdgeS004G029082F03LogP2 = N3.frac (21713523235653244601075136084502605911258001) (20612881567331694237803178734902273320043315950481) := rfl
  have hBridge2 : q11EdgeS004G029082F03LogP1 = N3.frac (4659777165879635129001) (4540141139582743658672809) := rfl
  have hBridge3 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt4 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge8 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge10 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge9.trans hBridge8
  have hInt11 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (20612881567331694237803178734902273320043315950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4659777165879635129001 : Int) * (4659777165879635129001 : Int) * (20612881567331694237803178734902273320043315950481 : Int) = (21713523235653244601075136084502605911258001 : Int) * 4540141139582743658672809 * 4540141139582743658672809 := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogP1 * (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (21713523235653244601075136084502605911258001) (20612881567331694237803178734902273320043315950481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20612881567331694237803178734902273320043315950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (20612881567331694237803178734902273320043315950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21713523235653244601075136084502605911258001 : Int) * 20612881567331694237803178734902273320043315950481 = (21713523235653244601075136084502605911258001 : Int) * 20612881567331694237803178734902273320043315950481 := rfl
  have hBridge19 : (q11EdgeS004G029082F03LogP1 * (q11EdgeS004G029082F03LogY ^ 2)) = q11EdgeS004G029082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 1 q11EdgeS004G029082F03LogP1 q11EdgeS004G029082F03LogP2 q11EdgeS004G029082F03LogP1_exact hBridge19
theorem q11EdgeS004G029082F03LogP3_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F03LogP3 := by
  have hBridge1 : q11EdgeS004G029082F03LogP3 = N3.frac (101180179764293880862709506313003687521259129271017261867828387001) (93585391609189449487955637793209602373397653917242385203477068160825171129) := rfl
  have hBridge2 : q11EdgeS004G029082F03LogP2 = N3.frac (21713523235653244601075136084502605911258001) (20612881567331694237803178734902273320043315950481) := rfl
  have hBridge3 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt4 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge8 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge10 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge9.trans hBridge8
  have hInt11 : (20612881567331694237803178734902273320043315950481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (93585391609189449487955637793209602373397653917242385203477068160825171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21713523235653244601075136084502605911258001 : Int) * (4659777165879635129001 : Int) * (93585391609189449487955637793209602373397653917242385203477068160825171129 : Int) = (101180179764293880862709506313003687521259129271017261867828387001 : Int) * 20612881567331694237803178734902273320043315950481 * 4540141139582743658672809 := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogP2 * (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (101180179764293880862709506313003687521259129271017261867828387001) (93585391609189449487955637793209602373397653917242385203477068160825171129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (93585391609189449487955637793209602373397653917242385203477068160825171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (93585391609189449487955637793209602373397653917242385203477068160825171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (101180179764293880862709506313003687521259129271017261867828387001 : Int) * 93585391609189449487955637793209602373397653917242385203477068160825171129 = (101180179764293880862709506313003687521259129271017261867828387001 : Int) * 93585391609189449487955637793209602373397653917242385203477068160825171129 := rfl
  have hBridge19 : (q11EdgeS004G029082F03LogP2 * (q11EdgeS004G029082F03LogY ^ 2)) = q11EdgeS004G029082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 2 q11EdgeS004G029082F03LogP2 q11EdgeS004G029082F03LogP3 q11EdgeS004G029082F03LogP2_exact hBridge19
theorem q11EdgeS004G029082F03LogP4_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F03LogP4 := by
  have hBridge1 : q11EdgeS004G029082F03LogP4 = N3.frac (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001) (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361) := rfl
  have hBridge2 : q11EdgeS004G029082F03LogP3 = N3.frac (101180179764293880862709506313003687521259129271017261867828387001) (93585391609189449487955637793209602373397653917242385203477068160825171129) := rfl
  have hBridge3 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt4 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge8 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge10 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge9.trans hBridge8
  have hInt11 : (93585391609189449487955637793209602373397653917242385203477068160825171129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (101180179764293880862709506313003687521259129271017261867828387001 : Int) * (4659777165879635129001 : Int) * (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 : Int) = (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001 : Int) * 93585391609189449487955637793209602373397653917242385203477068160825171129 * 4540141139582743658672809 := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogP3 * (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001) (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001 : Int) * 424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 = (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001 : Int) * 424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 := rfl
  have hBridge19 : (q11EdgeS004G029082F03LogP3 * (q11EdgeS004G029082F03LogY ^ 2)) = q11EdgeS004G029082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 3 q11EdgeS004G029082F03LogP3 q11EdgeS004G029082F03LogP4 q11EdgeS004G029082F03LogP3_exact hBridge19
theorem q11EdgeS004G029082F03LogP5_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F03LogP5 := by
  have hBridge1 : q11EdgeS004G029082F03LogP5 = N3.frac (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001) (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049) := rfl
  have hBridge2 : q11EdgeS004G029082F03LogP4 = N3.frac (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001) (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361) := rfl
  have hBridge3 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt4 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge8 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge10 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge9.trans hBridge8
  have hInt11 : (424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (471477091305253348872593275212102327428386765181420801278792170119647653576354386516001 : Int) * (4659777165879635129001 : Int) * (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 : Int) = (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001 : Int) * 424890886508842723569696536104738730215174683711567444592386281960594660595008771205406072444131361 * 4540141139582743658672809 := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogP4 * (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001) (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001 : Int) * 1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 = (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001 : Int) * 1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 := rfl
  have hBridge19 : (q11EdgeS004G029082F03LogP4 * (q11EdgeS004G029082F03LogY ^ 2)) = q11EdgeS004G029082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 4 q11EdgeS004G029082F03LogP4 q11EdgeS004G029082F03LogP5 q11EdgeS004G029082F03LogP4_exact hBridge19
theorem q11EdgeS004G029082F03LogP6_exact : (q11EdgeS004G029082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F03LogP6 := by
  have hBridge1 : q11EdgeS004G029082F03LogP6 = N3.frac (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001) (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641) := rfl
  have hBridge2 : q11EdgeS004G029082F03LogP5 = N3.frac (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001) (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049) := rfl
  have hBridge3 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hInt4 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge8 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge10 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge9.trans hBridge8
  have hInt11 : (1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2196978184299567411647601423170445800548752547604483064834598734805664590309591755593148816703459754585645001 : Int) * (4659777165879635129001 : Int) * (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 : Int) = (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001 : Int) * 1929064593672579406300480447855738863298345379130159747999409338257324877198636706565532329578605731573604343136722114863049 * 4540141139582743658672809 := rfl
  have hBridge15 : (q11EdgeS004G029082F03LogP5 * (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001) (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001 : Int) * 8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 = (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001 : Int) * 8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 := rfl
  have hBridge19 : (q11EdgeS004G029082F03LogP5 * (q11EdgeS004G029082F03LogY ^ 2)) = q11EdgeS004G029082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03LogY ^ 2) 5 q11EdgeS004G029082F03LogP5 q11EdgeS004G029082F03LogP6 q11EdgeS004G029082F03LogP5_exact hBridge19
def q11EdgeS004G029082F03LogPositive : QI := ⟨((3740143338831 : Rat) / 1099511627776), ((3740143338833 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082F03LogPositive_exact : logPos q11EdgeS004G029082F03LogArgument q11EdgeS004G029082F03LogK = q11EdgeS004G029082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G029082F03LogArgument q11EdgeS004G029082F03LogK q11EdgeS004G029082F03LogDown q11EdgeS004G029082F03LogUp q11EdgeS004G029082F03LogY q11EdgeS004G029082F03LogH0 q11EdgeS004G029082F03LogP6 q11EdgeS004G029082F03LogPositive
    q11EdgeS004G029082F03LogDown_exact q11EdgeS004G029082F03LogUp_exact q11EdgeS004G029082F03LogY_exact q11EdgeS004G029082F03LogH0_exact q11EdgeS004G029082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F03LogDown = N3.frac (1031249067277) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G029082F03LogUp = N3.frac (515624533639) (549755813888) := rfl
  have hBridge6 : q11EdgeS004G029082F03LogY = N3.frac (-68262560499) (2130760695053) := rfl
  have hBridge7 : q11EdgeS004G029082F03LogH0 = N3.frac (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524) (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695) := rfl
  have hBridge8 : q11EdgeS004G029082F03LogP6 = N3.frac (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001) (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1031249067277 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1031249067276 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G029082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2130760695053 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2130760695052 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-68262560499 : Int) * 1 < (0 : Int) * 2130760695053 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68262560498 rfl
  have hBridge16 : q11EdgeS004G029082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G029082F03LogY) = N3.frac (68262560499) (2130760695053) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-68262560499) (2130760695053))
  have hInt18 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-68262560499 : Int) * (106134873130080240676406453521101305359664619353488185109545128528380027205566568421412590622093690213933886032575217438409524 : Int) * (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) = (-7245038198095791925897676215398209430221979032967293502722035278539272445583253786438499894380990574274826148084836865157509938387792476 : Int) * 2130760695053 * 106098552651991867346526424632065637481408995852158786139967513604152868245925018861104278126823315236548238872519716317467695 := rfl
  have hBridge22 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0) = N3.frac (-7245038198095791925897676215398209430221979032967293502722035278539272445583253786438499894380990574274826148084836865157509938387792476) (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-7245038198095791925897676215398209430221979032967293502722035278539272445583253786438499894380990574274826148084836865157509938387792476 : Int) * (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) = (-14490076396191583851795352430796418860443958065934587005444070557078544891166507572876999788761981148549652296169673730315019876775584952 : Int) * 1 * 226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) = N3.frac (-14490076396191583851795352430796418860443958065934587005444070557078544891166507572876999788761981148549652296169673730315019876775584952) (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (18661682702062723803123737290061738877034012355349433683820239810243893841623533424184195407977339108621370220894426923723582083268993694655662452893198897630973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (68262560499 : Int) * (10237428777134824932732380871684278792089987872739326300947174540647028675392568103747731444980377863567430937244157806757425774001 : Int) * (18661682702062723803123737290061738877034012355349433683820239810243893841623533424184195407977339108621370220894426923723582083268993694655662452893198897630973 : Int) = (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * 2130760695053 * 8758225522645347017921941674502249051616466557552001847992593890183564872564821027890351569254542906542059828472524810119297919719075212672135134641 := rfl
  have hBridge32 : ((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) = N3.frac (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499) (18661682702062723803123737290061738877034012355349433683820239810243893841623533424184195407977339108621370220894426923723582083268993694655662452893198897630973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2130760695053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-68262560499 : Int) * (-68262560499 : Int) * (4540141139582743658672809 : Int) = (4659777165879635129001 : Int) * 2130760695053 * 2130760695053 := rfl
  have hBridge37 : (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) = N3.frac (4659777165879635129001) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G029082F03LogY ^ 2) = (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogY) := pow_two q11EdgeS004G029082F03LogY
  have hBridge39 : (q11EdgeS004G029082F03LogY ^ 2) = N3.frac (4659777165879635129001) (4540141139582743658672809) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4540141139582743658672809 - (4659777165879635129001 : Int) * 1) * (4540141139582743658672809 : Int) = (4535481362416864023543808 : Int) * 1 * 4540141139582743658672809 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2)) = N3.frac (4535481362416864023543808) (4540141139582743658672809) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (18661682702062723803123737290061738877034012355349433683820239810243893841623533424184195407977339108621370220894426923723582083268993694655662452893198897630973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4540141139582743658672809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (18642529270427346330859837427760119441542370404013930363228689255270113236215215837194126086876799769119618571987561451046897156614474140345013205057270894821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4535481362416864023543808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * 4540141139582743658672809 * (18642529270427346330859837427760119441542370404013930363228689255270113236215215837194126086876799769119618571987561451046897156614474140345013205057270894821376 : Int) = (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * 18661682702062723803123737290061738877034012355349433683820239810243893841623533424184195407977339108621370220894426923723582083268993694655662452893198897630973 * (4535481362416864023543808 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))) = N3.frac (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499) (18642529270427346330859837427760119441542370404013930363228689255270113236215215837194126086876799769119618571987561451046897156614474140345013205057270894821376) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (18642529270427346330859837427760119441542370404013930363228689255270113236215215837194126086876799769119618571987561451046897156614474140345013205057270894821376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * (9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 : Int) = (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * 1 * 18642529270427346330859837427760119441542370404013930363228689255270113236215215837194126086876799769119618571987561451046897156614474140345013205057270894821376 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2)))) = N3.frac (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499) (9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS004G029082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS004G029082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G029082F03LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G029082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((515624533639 : Int) * 1099511627776 - (1031249067277 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G029082F03LogUp - q11EdgeS004G029082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1031249067277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1031249067277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1031249067277 : Int) = (1 : Int) * 1099511627776 * (1031249067277 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G029082F03LogUp - q11EdgeS004G029082F03LogDown) / q11EdgeS004G029082F03LogDown) = N3.frac (1) (1031249067277) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-14490076396191583851795352430796418860443958065934587005444070557078544891166507572876999788761981148549652296169673730315019876775584952 : Int) * 9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 - (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * 226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835) * (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 : Int) = (-2987248701587429452996509877910482045896207051711936246607857821206831580017367188476380107350721905591961880758511546594976704210312354069339165231614873367823 : Int) * 226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 * 9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) = N3.frac (-2987248701587429452996509877910482045896207051711936246607857821206831580017367188476380107350721905591961880758511546594976704210312354069339165231614873367823) (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G029082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2987248701587429452996509877910482045896207051711936246607857821206831580017367188476380107350721905591961880758511546594976704210312354069339165231614873367823 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440) * (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 : Int) = (3023871590179437391406069328100460354767329644648571360552529469181683589395386745817540512813600216806816772286072557954516759133880719226787621408918707754810323363786660973 : Int) * 46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogK : Rat) * L2.lo)) = N3.frac (3023871590179437391406069328100460354767329644648571360552529469181683589395386745817540512813600216806816772286072557954516759133880719226787621408918707754810323363786660973) (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (4236938470551669620649963051763663509441447819094075082551974830743207553685276326635028656108363583890822402724445784328840262866925940987503001149379748823040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-14490076396191583851795352430796418860443958065934587005444070557078544891166507572876999788761981148549652296169673730315019876775584952 : Int) * 9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 + (698833101253369574850417754629658437072225439815044574474908383084030329558573012757057226396977733779652122319633594618081927915245163786499 : Int) * 226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835) * (4236938470551669620649963051763663509441447819094075082551974830743207553685276326635028656108363583890822402724445784328840262866925940987503001149379748823040 : Int) = (-271568063780675404182561715034253299762911773219577443262327583914216894115298487057825164705908343456489965162612200799859589183088764353501807825378475954803 : Int) * 226070625792875507692188019354251197511004560367712649186117962230024998650950726123408686128621872056353250568573183802053851403073812835 * 9321264635213673165429918713880059720771185202006965181614344627635056618107607918597063043438399884559809285993780725523448578307237070172506602528635447410688 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) = N3.frac (-271568063780675404182561715034253299762911773219577443262327583914216894115298487057825164705908343456489965162612200799859589183088764353501807825378475954803) (4236938470551669620649963051763663509441447819094075082551974830743207553685276326635028656108363583890822402724445784328840262866925940987503001149379748823040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (4236938470551669620649963051763663509441447819094075082551974830743207553685276326635028656108363583890822402724445784328840262866925940987503001149379748823040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1031249067277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-271568063780675404182561715034253299762911773219577443262327583914216894115298487057825164705908343456489965162612200799859589183088764353501807825378475954803 : Int) * 1031249067277 + (1 : Int) * 4236938470551669620649963051763663509441447819094075082551974830743207553685276326635028656108363583890822402724445784328840262866925940987503001149379748823040) * (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 : Int) = (-2987248701542235394779476407179266286788531664222456984277810151779939689407576653416462441414097550613575342925411050446615353953616577574301029817328760720113 : Int) * 4236938470551669620649963051763663509441447819094075082551974830743207553685276326635028656108363583890822402724445784328840262866925940987503001149379748823040 * 1031249067277 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogUp - q11EdgeS004G029082F03LogDown) / q11EdgeS004G029082F03LogDown)) = N3.frac (-2987248701542235394779476407179266286788531664222456984277810151779939689407576653416462441414097550613575342925411050446615353953616577574301029817328760720113) (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G029082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2987248701542235394779476407179266286788531664222456984277810151779939689407576653416462441414097550613575342925411050446615353953616577574301029817328760720113 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440) * (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 : Int) = (3023871590180299399662029126657962292409301678251028039998737036386675235592708621404065363303966476437846151442548778910601136087130465447054428008954700175045435841341285267 : Int) * 46606323176068365827149593569400298603855926010034825908071723138175283090538039592985315217191999422799046429968903627617242891536185350862533012643177237053440 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogUp - q11EdgeS004G029082F03LogDown) / q11EdgeS004G029082F03LogDown)) + ((q11EdgeS004G029082F03LogK : Rat) * L2.hi)) = N3.frac (3023871590180299399662029126657962292409301678251028039998737036386675235592708621404065363303966476437846151442548778910601136087130465447054428008954700175045435841341285267) (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3740143338831 : Int) * 888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 ≤ (3023871590179437391406069328100460354767329644648571360552529469181683589395386745817540512813600216806816772286072557954516759133880719226787621408918707754810323363786660973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 35130196533703261112385199506412610357882749199617828454667623869343865025758552754219534586722408015924026409063014970546353054319971704483841080232123045995417619081986048 rfl
  have hInt115 : (3023871590179437391406069328100460354767329644648571360552529469181683589395386745817540512813600216806816772286072557954516759133880719226787621408918707754810323363786660973 : Int) * 1099511627776 < ((3740143338831 : Int)+1) * 888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 853814871369212041682063530378694403418055780960043005058052925488552617261420241972825814862282707927966477092235958639706845407902801863908588512723985754004582380918013951 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogK : Rat) * L2.lo))) = N3.frac (3740143338831) 1099511627776 := root129_rdn_cert (3740143338831 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3740143338833 : Int)-1) * 888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 < (3023871590180299399662029126657962292409301678251028039998737036386675235592708621404065363303966476437846151442548778910601136087130465447054428008954700175045435841341285267 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93973229297496923493948662620023361488057109463481442471226657410703300691872851764812118479467126887889038569140356430701074296557163963045617647582375072528639071136776191 rfl
  have hInt119 : (3023871590180299399662029126657962292409301678251028039998737036386675235592708621404065363303966476437846151442548778910601136087130465447054428008954700175045435841341285267 : Int) * 1099511627776 ≤ (3740143338833 : Int) * 888945067902915302794448729885107013775938530159660833512720549357896482287178794727045349449005115943890503501298973610253198462222773568392429592956108800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 794971838605418379300500067265083652287881420696179391041493891947193181595305942962233230969537989056001464932158617179552124165665609605346811945373733727471360928863223808 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogUp - q11EdgeS004G029082F03LogDown) / q11EdgeS004G029082F03LogDown)) + ((q11EdgeS004G029082F03LogK : Rat) * L2.hi))) = N3.frac (3740143338833) 1099511627776 := root129_rup_cert (3740143338833 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G029082F03LogPositive.lo = N3.frac (3740143338831) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G029082F03LogPositive.hi = N3.frac (3740143338833) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3740143338831 : Int) * 1099511627776 = (3740143338831 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogK : Rat) * L2.lo))) = q11EdgeS004G029082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3740143338833 : Int) * 1099511627776 = (3740143338833 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G029082F03LogY * q11EdgeS004G029082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G029082F03LogY) * q11EdgeS004G029082F03LogP6) / ((1 : Rat) - (q11EdgeS004G029082F03LogY ^ 2))))) + ((q11EdgeS004G029082F03LogUp - q11EdgeS004G029082F03LogDown) / q11EdgeS004G029082F03LogDown)) + ((q11EdgeS004G029082F03LogK : Rat) * L2.hi))) = q11EdgeS004G029082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G029082F03LogValue : QI := ⟨((3740143338831 : Rat) / 1099511627776), ((3740143338833 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G029082F03LogValue_exact : logI q11EdgeS004G029082F03LogArgument = q11EdgeS004G029082F03LogValue := by
  refine q11LogI082_exact q11EdgeS004G029082F03LogArgument q11EdgeS004G029082F03LogK q11EdgeS004G029082F03LogPositive q11EdgeS004G029082F03LogValue q11EdgeS004G029082F03LogK_exact q11EdgeS004G029082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F03LogArgument = N3.frac (4548279678041994466523869749496895476265241) (151542148954019096045439534119406025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (151542148954019096045439534119406025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151542148954019096045439534119406024999999 rfl
  have hInt7 : (0 : Int) * 151542148954019096045439534119406025000000 < (4548279678041994466523869749496895476265241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4548279678041994466523869749496895476265240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G029082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F03LogPositive.lo = N3.frac (3740143338831) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G029082F03LogPositive.hi = N3.frac (3740143338833) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G029082F03LogValue.lo = N3.frac (3740143338831) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G029082F03LogValue.hi = N3.frac (3740143338833) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3740143338831 : Int) * 1099511627776 = (3740143338831 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G029082F03LogPositive.lo = q11EdgeS004G029082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3740143338833 : Int) * 1099511627776 = (3740143338833 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G029082F03LogPositive.hi = q11EdgeS004G029082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G029082F03AtanMagnitude : Rat := ((700987181191267054807 : Rat) / 118242887637500000000)
def q11EdgeS004G029082F03AtanReduced : Rat := ((118242887637500000000 : Rat) / 700987181191267054807)
def q11EdgeS004G029082F03AtanRatio : Rat := ((-228015630641267054807 : Rat) / 2922191612402568219228)
def q11EdgeS004G029082F03AtanDown : Rat := ((-21448442681 : Rat) / 274877906944)
def q11EdgeS004G029082F03AtanUp : Rat := ((-85793770723 : Rat) / 1099511627776)
def q11EdgeS004G029082F03AtanIndex : Nat := 1
theorem q11EdgeS004G029082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G029082F03AtanArgument = q11EdgeS004G029082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G029082F03AtanArgument = N3.frac (700987181191267054807) (118242887637500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (0 : Int) * 118242887637500000000 ≤ (700987181191267054807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 700987181191267054807 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G029082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G029082F03AtanMagnitude = N3.frac (700987181191267054807) (118242887637500000000) := rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (700987181191267054807 : Int) * 118242887637500000000 = (700987181191267054807 : Int) * 118242887637500000000 := rfl
  have hBridge11 : q11EdgeS004G029082F03AtanArgument = q11EdgeS004G029082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G029082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G029082F03AtanMagnitude = q11EdgeS004G029082F03AtanReduced := by
  have hBridge1 : q11EdgeS004G029082F03AtanMagnitude = N3.frac (700987181191267054807) (118242887637500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt5 : (1 : Int) * 118242887637500000000 < (700987181191267054807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582744293553767054806 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (118242887637500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 118242887637500000000 * (700987181191267054807 : Int) = (118242887637500000000 : Int) * 1 * (700987181191267054807 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G029082F03AtanMagnitude) = N3.frac (118242887637500000000) (700987181191267054807) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G029082F03AtanReduced = N3.frac (118242887637500000000) (700987181191267054807) := rfl
  have hInt14 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (118242887637500000000 : Int) * 700987181191267054807 = (118242887637500000000 : Int) * 700987181191267054807 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G029082F03AtanMagnitude) = q11EdgeS004G029082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G029082F03AtanIndex_exact : atIdx q11EdgeS004G029082F03AtanReduced = q11EdgeS004G029082F03AtanIndex := by
  have hBridge1 : q11EdgeS004G029082F03AtanReduced = N3.frac (118242887637500000000) (700987181191267054807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (700987181191267054807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700987181191267054806 rfl
  have hInt12 : (1 : Int) * 700987181191267054807 ≤ (118242887637500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 244955919908732945193 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G029082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (700987181191267054807 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 700987181191267054806 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (118242887637500000000 : Int) * 8 < (3 : Int) * 700987181191267054807 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1157018442473801164420 rfl
  have hBridge25 : q11EdgeS004G029082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS004G029082F03AtanIndex]
theorem q11EdgeS004G029082F03AtanRatio_exact : (q11EdgeS004G029082F03AtanReduced - (q11EdgeS004G029082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G029082F03AtanReduced * ((q11EdgeS004G029082F03AtanIndex : Rat) / 4)) = q11EdgeS004G029082F03AtanRatio := by
  have hBridge1 : q11EdgeS004G029082F03AtanReduced = N3.frac (118242887637500000000) (700987181191267054807) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS004G029082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS004G029082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS004G029082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2803948724765068219228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((118242887637500000000 : Int) * 4 - (1 : Int) * 700987181191267054807) * (2803948724765068219228 : Int) = (-228015630641267054807 : Int) * 700987181191267054807 * 4 := rfl
  have hBridge16 : (q11EdgeS004G029082F03AtanReduced - ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-228015630641267054807) (2803948724765068219228) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (118242887637500000000 : Int) * (1 : Int) * (700987181191267054807 : Int) = (29560721909375000000 : Int) * 700987181191267054807 * 4 := rfl
  have hBridge22 : (q11EdgeS004G029082F03AtanReduced * ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (29560721909375000000) (700987181191267054807) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 700987181191267054807 + (29560721909375000000 : Int) * 1) * (700987181191267054807 : Int) = (730547903100642054807 : Int) * 1 * 700987181191267054807 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G029082F03AtanReduced * ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (730547903100642054807) (700987181191267054807) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2803948724765068219228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (700987181191267054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2922191612402568219228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (730547903100642054807 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-228015630641267054807 : Int) * 700987181191267054807 * (2922191612402568219228 : Int) = (-228015630641267054807 : Int) * 2803948724765068219228 * (730547903100642054807 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G029082F03AtanReduced - ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F03AtanReduced * ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-228015630641267054807) (2922191612402568219228) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G029082F03AtanRatio = N3.frac (-228015630641267054807) (2922191612402568219228) := rfl
  have hInt35 : (2922191612402568219228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2922191612402568219228 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-228015630641267054807 : Int) * 2922191612402568219228 = (-228015630641267054807 : Int) * 2922191612402568219228 := rfl
  have hBridge38 : ((q11EdgeS004G029082F03AtanReduced - ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G029082F03AtanReduced * ((q11EdgeS004G029082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G029082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G029082F03AtanDown_exact : rdn q11EdgeS004G029082F03AtanRatio = q11EdgeS004G029082F03AtanDown := by
  have hBridge1 : q11EdgeS004G029082F03AtanRatio = N3.frac (-228015630641267054807) (2922191612402568219228) := rfl
  have hInt2 : 0 < (2922191612402568219228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-85793770724 : Int) * 2922191612402568219228 ≤ (-228015630641267054807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1311090439250024761840 rfl
  have hInt4 : (-228015630641267054807 : Int) * 1099511627776 < ((-85793770724 : Int)+1) * 2922191612402568219228 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1611101173152543457387 rfl
  have hBridge5 : (rdn q11EdgeS004G029082F03AtanRatio) = N3.frac (-85793770724) 1099511627776 := root129_rdn_cert (-85793770724 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85793770724 : Int) * 274877906944 = (-21448442681 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G029082F03AtanRatio) = q11EdgeS004G029082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G029082F03AtanUp_exact : rup q11EdgeS004G029082F03AtanRatio = q11EdgeS004G029082F03AtanUp := by
  have hBridge1 : q11EdgeS004G029082F03AtanRatio = N3.frac (-228015630641267054807) (2922191612402568219228) := rfl
  have hInt2 : 0 < (2922191612402568219228 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-85793770723 : Int)-1) * 2922191612402568219228 < (-228015630641267054807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1311090439250024761839 rfl
  have hInt4 : (-228015630641267054807 : Int) * 1099511627776 ≤ (-85793770723 : Int) * 2922191612402568219228 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1611101173152543457388 rfl
  have hBridge5 : (rup q11EdgeS004G029082F03AtanRatio) = N3.frac (-85793770723) 1099511627776 := root129_rup_cert (-85793770723 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G029082F03AtanUp = N3.frac (-85793770723) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-85793770723 : Int) * 1099511627776 = (-85793770723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G029082F03AtanRatio) = q11EdgeS004G029082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G029082F03AtanH0 : Rat := ((8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS004G029082F03AtanH1 : Rat := ((37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS004G029082F03AtanH2 : Rat := ((297637976263191696757993128394231519142529972489903629748407753592781333 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS004G029082F03AtanH3 : Rat := ((562526951984413644674422253042067210860675373535 : Rat) / (693 * 2 ^ 152))
def q11EdgeS004G029082F03AtanH4 : Rat := ((826996179744096275400647 : Rat) / (99 * 2 ^ 76))
def q11EdgeS004G029082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G029082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G029082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G029082F03AtanP1 : Rat := ((460035693440142467761 : Rat) / (1 * 2 ^ 76))
def q11EdgeS004G029082F03AtanP2 : Rat := ((211632839238952739544048978672742924353121 : Rat) / (1 * 2 ^ 152))
def q11EdgeS004G029082F03AtanP3 : Rat := ((97358659953997816252294727869826718850507325099387421522232081 : Rat) / (1 * 2 ^ 228))
def q11EdgeS004G029082F03AtanP4 : Rat := ((44788458644340414370167713558732182500024775509988817651514624587865084256302440641 : Rat) / (1 * 2 ^ 304))
def q11EdgeS004G029082F03AtanP5 : Rat := ((20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801 : Rat) / (1 * 2 ^ 380))
def q11EdgeS004G029082F03AtanP6 : Rat := ((9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS004G029082F03AtanH6_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 6 0 = q11EdgeS004G029082F03AtanH6 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G029082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G029082F03AtanH5_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 5 1 = q11EdgeS004G029082F03AtanH5 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-460035693440142467761 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH6)) = q11EdgeS004G029082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F03AtanDown ^ 2) 5 0 q11EdgeS004G029082F03AtanH6 q11EdgeS004G029082F03AtanH5 q11EdgeS004G029082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_cb84d3c10e30ff0d : q11EdgeS004G029082F03AtanH4 = N3.frac (826996179744096275400647) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanH4_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 4 2 = q11EdgeS004G029082F03AtanH4 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH4 = N3.frac (826996179744096275400647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cb84d3c10e30ff0d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-460035693440142467761 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-460035693440142467761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH5) = N3.frac (-460035693440142467761) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-460035693440142467761 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826996179744096275400647 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH5)) = N3.frac (826996179744096275400647) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826996179744096275400647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826996179744096275400647 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH5)) = q11EdgeS004G029082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F03AtanDown ^ 2) 4 1 q11EdgeS004G029082F03AtanH5 q11EdgeS004G029082F03AtanH4 q11EdgeS004G029082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_5e1f62f0c379678d : q11EdgeS004G029082F03AtanH3 = N3.frac (562526951984413644674422253042067210860675373535) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanH3_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 3 3 = q11EdgeS004G029082F03AtanH3 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH3 = N3.frac (562526951984413644674422253042067210860675373535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5e1f62f0c379678d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F03AtanH4 = N3.frac (826996179744096275400647) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_cb84d3c10e30ff0d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-460035693440142467761 : Int) * (826996179744096275400647 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-380447761020924032094141551418980449556041367 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH4) = N3.frac (-380447761020924032094141551418980449556041367) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-380447761020924032094141551418980449556041367 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562526951984413644674422253042067210860675373535 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH4)) = N3.frac (562526951984413644674422253042067210860675373535) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562526951984413644674422253042067210860675373535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562526951984413644674422253042067210860675373535 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH4)) = q11EdgeS004G029082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F03AtanDown ^ 2) 3 2 q11EdgeS004G029082F03AtanH4 q11EdgeS004G029082F03AtanH3 q11EdgeS004G029082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4e4a62f2a55b62a6 : q11EdgeS004G029082F03AtanH2 = N3.frac (297637976263191696757993128394231519142529972489903629748407753592781333) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanH2_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 2 4 = q11EdgeS004G029082F03AtanH2 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH2 = N3.frac (297637976263191696757993128394231519142529972489903629748407753592781333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4e4a62f2a55b62a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F03AtanH3 = N3.frac (562526951984413644674422253042067210860675373535) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5e1f62f0c379678d
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-460035693440142467761 : Int) * (562526951984413644674422253042067210860675373535 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-258782476434919457054946978128429153351736973445247584413815370105135 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH3) = N3.frac (-258782476434919457054946978128429153351736973445247584413815370105135) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-258782476434919457054946978128429153351736973445247584413815370105135 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (297637976263191696757993128394231519142529972489903629748407753592781333 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH3)) = N3.frac (297637976263191696757993128394231519142529972489903629748407753592781333) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (297637976263191696757993128394231519142529972489903629748407753592781333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (297637976263191696757993128394231519142529972489903629748407753592781333 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH3)) = q11EdgeS004G029082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F03AtanDown ^ 2) 2 3 q11EdgeS004G029082F03AtanH3 q11EdgeS004G029082F03AtanH2 q11EdgeS004G029082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_8f80d8e2b8a30647 : q11EdgeS004G029082F03AtanH1 = N3.frac (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanH1_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 1 5 = q11EdgeS004G029082F03AtanH1 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH1 = N3.frac (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8f80d8e2b8a30647
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F03AtanH2 = N3.frac (297637976263191696757993128394231519142529972489903629748407753592781333) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_4e4a62f2a55b62a6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-460035693440142467761 : Int) * (297637976263191696757993128394231519142529972489903629748407753592781333 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-136924092804358055981780356751346152844494121780224804595137801825163840550911958782275105413 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH2) = N3.frac (-136924092804358055981780356751346152844494121780224804595137801825163840550911958782275105413) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-136924092804358055981780356751346152844494121780224804595137801825163840550911958782275105413 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH2)) = N3.frac (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH2)) = q11EdgeS004G029082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F03AtanDown ^ 2) 1 4 q11EdgeS004G029082F03AtanH2 q11EdgeS004G029082F03AtanH1 q11EdgeS004G029082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4b089f65b083b4ed : q11EdgeS004G029082F03AtanH0 = N3.frac (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanH0_exact : hsum (-q11EdgeS004G029082F03AtanDown ^ 2) 0 6 = q11EdgeS004G029082F03AtanH0 := by
  have hBridge1 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge8 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (-460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G029082F03AtanH0 = N3.frac (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b089f65b083b4ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G029082F03AtanH1 = N3.frac (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_8f80d8e2b8a30647
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-460035693440142467761 : Int) * (37507500749856944818259095965053962263386641793166277107160737702243802579075550371486908403067 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-17254789116667103199920175925869663462176691052399976529349468582993842710775028208526196430197958825861477041022987 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH1) = N3.frac (-17254789116667103199920175925869663462176691052399976529349468582993842710775028208526196430197958825861477041022987) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-17254789116667103199920175925869663462176691052399976529349468582993842710775028208526196430197958825861477041022987 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH1)) = N3.frac (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G029082F03AtanDown ^ 2)) * q11EdgeS004G029082F03AtanH1)) = q11EdgeS004G029082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G029082F03AtanDown ^ 2) 0 5 q11EdgeS004G029082F03AtanH1 q11EdgeS004G029082F03AtanH0 q11EdgeS004G029082F03AtanH1_exact hBridge33
theorem q11EdgeS004G029082F03AtanP0_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G029082F03AtanP0 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G029082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_6c6cdce8f6eb6679 : q11EdgeS004G029082F03AtanP1 = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanP1_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G029082F03AtanP1 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP1 = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6c6cdce8f6eb6679
  have hBridge2 : q11EdgeS004G029082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge10 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (460035693440142467761 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03AtanP0 * (q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (460035693440142467761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (460035693440142467761 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F03AtanP0 * (q11EdgeS004G029082F03AtanDown ^ 2)) = q11EdgeS004G029082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03AtanDown ^ 2) 0 q11EdgeS004G029082F03AtanP0 q11EdgeS004G029082F03AtanP1 q11EdgeS004G029082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5ea67dd9e589548e : q11EdgeS004G029082F03AtanP2 = N3.frac (211632839238952739544048978672742924353121) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanP2_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G029082F03AtanP2 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP2 = N3.frac (211632839238952739544048978672742924353121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ea67dd9e589548e
  have hBridge2 : q11EdgeS004G029082F03AtanP1 = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_6c6cdce8f6eb6679
  have hBridge3 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge10 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (460035693440142467761 : Int) * (460035693440142467761 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (211632839238952739544048978672742924353121 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03AtanP1 * (q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (211632839238952739544048978672742924353121) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (211632839238952739544048978672742924353121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (211632839238952739544048978672742924353121 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F03AtanP1 * (q11EdgeS004G029082F03AtanDown ^ 2)) = q11EdgeS004G029082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03AtanDown ^ 2) 1 q11EdgeS004G029082F03AtanP1 q11EdgeS004G029082F03AtanP2 q11EdgeS004G029082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a5cb9bef615d8085 : q11EdgeS004G029082F03AtanP3 = N3.frac (97358659953997816252294727869826718850507325099387421522232081) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanP3_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G029082F03AtanP3 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP3 = N3.frac (97358659953997816252294727869826718850507325099387421522232081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5cb9bef615d8085
  have hBridge2 : q11EdgeS004G029082F03AtanP2 = N3.frac (211632839238952739544048978672742924353121) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_5ea67dd9e589548e
  have hBridge3 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge10 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (211632839238952739544048978672742924353121 : Int) * (460035693440142467761 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (97358659953997816252294727869826718850507325099387421522232081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03AtanP2 * (q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (97358659953997816252294727869826718850507325099387421522232081) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97358659953997816252294727869826718850507325099387421522232081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (97358659953997816252294727869826718850507325099387421522232081 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F03AtanP2 * (q11EdgeS004G029082F03AtanDown ^ 2)) = q11EdgeS004G029082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03AtanDown ^ 2) 2 q11EdgeS004G029082F03AtanP2 q11EdgeS004G029082F03AtanP3 q11EdgeS004G029082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_b6e298737161ab2f : q11EdgeS004G029082F03AtanP4 = N3.frac (44788458644340414370167713558732182500024775509988817651514624587865084256302440641) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanP4_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G029082F03AtanP4 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP4 = N3.frac (44788458644340414370167713558732182500024775509988817651514624587865084256302440641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b6e298737161ab2f
  have hBridge2 : q11EdgeS004G029082F03AtanP3 = N3.frac (97358659953997816252294727869826718850507325099387421522232081) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5cb9bef615d8085
  have hBridge3 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge10 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97358659953997816252294727869826718850507325099387421522232081 : Int) * (460035693440142467761 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (44788458644340414370167713558732182500024775509988817651514624587865084256302440641 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03AtanP3 * (q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (44788458644340414370167713558732182500024775509988817651514624587865084256302440641) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (44788458644340414370167713558732182500024775509988817651514624587865084256302440641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (44788458644340414370167713558732182500024775509988817651514624587865084256302440641 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F03AtanP3 * (q11EdgeS004G029082F03AtanDown ^ 2)) = q11EdgeS004G029082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03AtanDown ^ 2) 3 q11EdgeS004G029082F03AtanP3 q11EdgeS004G029082F03AtanP4 q11EdgeS004G029082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1b39abadf4fa831e : q11EdgeS004G029082F03AtanP5 = N3.frac (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanP5_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G029082F03AtanP5 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP5 = N3.frac (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1b39abadf4fa831e
  have hBridge2 : q11EdgeS004G029082F03AtanP4 = N3.frac (44788458644340414370167713558732182500024775509988817651514624587865084256302440641) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_b6e298737161ab2f
  have hBridge3 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge10 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (44788458644340414370167713558732182500024775509988817651514624587865084256302440641 : Int) * (460035693440142467761 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03AtanP4 * (q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F03AtanP4 * (q11EdgeS004G029082F03AtanDown ^ 2)) = q11EdgeS004G029082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03AtanDown ^ 2) 4 q11EdgeS004G029082F03AtanP4 q11EdgeS004G029082F03AtanP5 q11EdgeS004G029082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3d40ef771f8e2edf : q11EdgeS004G029082F03AtanP6 = N3.frac (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanP6_exact : (q11EdgeS004G029082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G029082F03AtanP6 := by
  have hBridge1 : q11EdgeS004G029082F03AtanP6 = N3.frac (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d40ef771f8e2edf
  have hBridge2 : q11EdgeS004G029082F03AtanP5 = N3.frac (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1b39abadf4fa831e
  have hBridge3 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-21448442681 : Int) * (-21448442681 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (460035693440142467761 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G029082F03AtanDown ^ 2) = (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanDown) := pow_two q11EdgeS004G029082F03AtanDown
  have hBridge10 : (q11EdgeS004G029082F03AtanDown ^ 2) = N3.frac (460035693440142467761) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (20604289630564285767618745230247779762988732334957457287171678328565636811835908656970944853896958674801 : Int) * (460035693440142467761 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G029082F03AtanP5 * (q11EdgeS004G029082F03AtanDown ^ 2)) = N3.frac (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G029082F03AtanP5 * (q11EdgeS004G029082F03AtanDown ^ 2)) = q11EdgeS004G029082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G029082F03AtanDown ^ 2) 5 q11EdgeS004G029082F03AtanP5 q11EdgeS004G029082F03AtanP6 q11EdgeS004G029082F03AtanP5_exact hBridge19
def q11EdgeS004G029082F03AtanSeries : QI := ⟨((-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889 : Rat) / (45045 * 2 ^ 494)), ((-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS004G029082F03AtanShifted : QI := ⟨((36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191 : Rat) / (4295825958251953125 * 2 ^ 494)), ((36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G029082F03AtanPositive : QI := ⟨((308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943 : Rat) / (4295825958251953125 * 2 ^ 494)), ((308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889 : Rat) / (4295825958251953125 * 2 ^ 494))⟩
def q11EdgeS004G029082F03AtanValue : QI := ⟨((1543372222481 : Rat) / 1099511627776), ((1543372222483 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_5bcd45dcc7c21ab0 : q11EdgeS004G029082F03AtanSeries.lo = N3.frac (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_458d7875d6b2d7ed : q11EdgeS004G029082F03AtanSeries.hi = N3.frac (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanSeries_exact : atser q11EdgeS004G029082F03AtanRatio = q11EdgeS004G029082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G029082F03AtanRatio q11EdgeS004G029082F03AtanDown q11EdgeS004G029082F03AtanUp q11EdgeS004G029082F03AtanH0 q11EdgeS004G029082F03AtanP6 q11EdgeS004G029082F03AtanSeries
    q11EdgeS004G029082F03AtanDown_exact q11EdgeS004G029082F03AtanUp_exact q11EdgeS004G029082F03AtanH0_exact q11EdgeS004G029082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F03AtanDown = N3.frac (-21448442681) (274877906944) := rfl
  have hBridge5 : q11EdgeS004G029082F03AtanUp = N3.frac (-85793770723) (1099511627776) := rfl
  have hBridge6 : q11EdgeS004G029082F03AtanH0 = N3.frac (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4b089f65b083b4ed
  have hBridge7 : q11EdgeS004G029082F03AtanP6 = N3.frac (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_3d40ef771f8e2edf
  have hInt8 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-21448442681 : Int) * 1 < (0 : Int) * 274877906944 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21448442680 rfl
  have hBridge11 : q11EdgeS004G029082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-21448442681 : Int) * (8515742177790012301209259445761481701200404344707773317498202821773970278429089644825875839393316584636323897109796853 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (-182649407986503190096771708208872968665827241481488041695501417543331460254683939970058446166850312580058878337710019365124682893 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanH0) = N3.frac (-182649407986503190096771708208872968665827241481488041695501417543331460254683939970058446166850312580058878337710019365124682893) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G029082F03AtanDown) = N3.frac (21448442681) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-21448442681) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (21448442681 : Int) * (9478708668038178068615474170499606635221503157276758331367193947180269374322206007120249146000246037824490660832548425590561 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) = N3.frac (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) / (13 : Rat)) = N3.frac (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-182649407986503190096771708208872968665827241481488041695501417543331460254683939970058446166850312580058878337710019365124682893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanH0) - (((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) / (13 : Rat))) = N3.frac (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-182649407986503190096771708208872968665827241481488041695501417543331460254683939970058446166850312580058878337710019365124682893 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (203303539556314719024370282775596834048595686207511079123818463739906149249289568769192541682425477554175945876886726645435941183134041 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-179407788017420054554934854843585991265271374313359383779575062246112213029411756029132525758107704598559104482837328249052224983988171834738582305073759 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanH0) + (((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) / (13 : Rat))) = N3.frac (-179407788017420054554934854843585991265271374313359383779575062246112213029411756029132525758107704598559104482837328249052224983988171834738582305073759) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-85793770723 : Int) * 274877906944 - (-21448442681 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge44 : (q11EdgeS004G029082F03AtanUp - q11EdgeS004G029082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-179407788017420054554934854843585991265271374313359383779575062246112213029411756029132525758107704598559104482837328249052224983988171834738582305073759 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanH0) + (((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F03AtanUp - q11EdgeS004G029082F03AtanDown)) = N3.frac (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G029082F03AtanSeries.lo = N3.frac (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bcd45dcc7c21ab0
  have hBridge53 : q11EdgeS004G029082F03AtanSeries.hi = N3.frac (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_458d7875d6b2d7ed
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanH0) - (((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) / (13 : Rat))) = q11EdgeS004G029082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G029082F03AtanDown * q11EdgeS004G029082F03AtanH0) + (((-q11EdgeS004G029082F03AtanDown) * q11EdgeS004G029082F03AtanP6) / (13 : Rat))) + (q11EdgeS004G029082F03AtanUp - q11EdgeS004G029082F03AtanDown)) = q11EdgeS004G029082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_bb3c66701feec421 : q11EdgeS004G029082F03AtanShifted.lo = N3.frac (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0cd21a385303a4a1 : q11EdgeS004G029082F03AtanShifted.hi = N3.frac (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanShifted_exact : atanS q11EdgeS004G029082F03AtanReduced = q11EdgeS004G029082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G029082F03AtanReduced q11EdgeS004G029082F03AtanRatio q11EdgeS004G029082F03AtanIndex q11EdgeS004G029082F03AtanSeries q11EdgeS004G029082F03AtanShifted
    q11EdgeS004G029082F03AtanIndex_exact q11EdgeS004G029082F03AtanRatio_exact q11EdgeS004G029082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G029082F03AtanSeries.lo = N3.frac (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_5bcd45dcc7c21ab0
  have hBridge9 : q11EdgeS004G029082F03AtanSeries.hi = N3.frac (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_458d7875d6b2d7ed
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-179407788017421463448463980104588830151331009199419340547680480297890541091365473578746823334819275102872963691396778688357151809003824705810981423977889 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS004G029082F03AtanSeries.lo) = N3.frac (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (-179407788015324665733437535650959156645987203801361958173676806756487910563997874638216173152909094942277409774953517190763952344947143602395481685584479 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS004G029082F03AtanSeries.hi) = N3.frac (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G029082F03AtanShifted.lo = N3.frac (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb3c66701feec421
  have hBridge21 : q11EdgeS004G029082F03AtanShifted.hi = N3.frac (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0cd21a385303a4a1
  have hInt22 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS004G029082F03AtanSeries.lo) = q11EdgeS004G029082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS004G029082F03AtanSeries.hi) = q11EdgeS004G029082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G029082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_fe89da3c4a5759bb : q11EdgeS004G029082F03AtanPositive.lo = N3.frac (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_49f2b3a15f8b75ef : q11EdgeS004G029082F03AtanPositive.hi = N3.frac (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS004G029082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G029082F03AtanPositive_exact : atanP q11EdgeS004G029082F03AtanMagnitude = q11EdgeS004G029082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G029082F03AtanMagnitude q11EdgeS004G029082F03AtanReduced q11EdgeS004G029082F03AtanShifted q11EdgeS004G029082F03AtanPositive
    q11EdgeS004G029082F03AtanReduced_exact q11EdgeS004G029082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F03AtanMagnitude = N3.frac (700987181191267054807) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (1 : Int) * 118242887637500000000 < (700987181191267054807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 582744293553767054806 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G029082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G029082F03AtanShifted.lo = N3.frac (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_bb3c66701feec421
  have hBridge24 : q11EdgeS004G029082F03AtanShifted.hi = N3.frac (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0cd21a385303a4a1
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (36716425465262265719670282264531699509545876861827519727745868566413084625074970190400102872639854833922195105518323779693297990731969463793099348539166245982359468497 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F03AtanShifted.hi) = N3.frac (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) - (36716425465062299506478844237957948349920388632339875771264303942434666422919028388813739698081649436603073069314567683682362465027526787761789437080380332008052934191 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) = (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F03AtanShifted.lo) = N3.frac (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G029082F03AtanPositive.lo = N3.frac (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe89da3c4a5759bb
  have hBridge46 : q11EdgeS004G029082F03AtanPositive.hi = N3.frac (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49f2b3a15f8b75ef
  have hInt47 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G029082F03AtanShifted.hi) = q11EdgeS004G029082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) = (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G029082F03AtanShifted.lo) = q11EdgeS004G029082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G029082F03AtanValue_exact : atanI q11EdgeS004G029082F03AtanArgument = q11EdgeS004G029082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G029082F03AtanArgument q11EdgeS004G029082F03AtanMagnitude q11EdgeS004G029082F03AtanPositive q11EdgeS004G029082F03AtanValue
    q11EdgeS004G029082F03AtanMagnitude_exact q11EdgeS004G029082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F03AtanArgument = N3.frac (700987181191267054807) (118242887637500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (118242887637500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118242887637499999999 rfl
  have hInt7 : (0 : Int) * 118242887637500000000 ≤ (700987181191267054807 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 700987181191267054807 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G029082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G029082F03AtanPositive.lo = N3.frac (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_fe89da3c4a5759bb
  have hBridge10 : q11EdgeS004G029082F03AtanPositive.hi = N3.frac (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889) (((4295825958251953125 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_49f2b3a15f8b75ef
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1543372222481 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) ≤ (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 174407277100630729156549782219277885876563505561095426115371668187101616644801901743691587143253325184368508951769863311582513585859664776198322068917645503177601056768 rfl
  have hInt13 : (308414926757604998580511711992820033592797098485392283574062106109966732416451789264336099303273707813877607108356926655334617478970096948880847448989919392294648464943 : Int) * 1099511627776 < ((1543372222481 : Int)+1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 45310165788406567816237791555773952002257749651941488713457590010280992691348633191182144751270105817028997473798513763926008389880242741960804459082354496822398943231 rfl
  have hBridge14 : (rdn q11EdgeS004G029082F03AtanPositive.lo) = N3.frac (1543372222481) 1099511627776 := root129_rdn_cert (1543372222481 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1543372222483 : Int)-1) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) < (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 174555011985823517096621062779038133828794577042848603509559087934981660626089281380538948452507446262410801057063116503972575729601424850139597037981535917718963748863 rfl
  have hInt17 : (308414926757804964794801737233838971237286524583755186719937777010010335192751877356909375524512665885871097804033299906352540536802381510289699970327404843859750631889 : Int) * 1099511627776 ≤ (1543372222483 : Int) * ((4295825958251953125 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 45162430903213779876166510996013704050026678170188311319270170262400948710061253554334783442015984738986705368505260571535946246138482668019529490018464082281036251136 rfl
  have hBridge18 : (rup q11EdgeS004G029082F03AtanPositive.hi) = N3.frac (1543372222483) 1099511627776 := root129_rup_cert (1543372222483 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G029082F03AtanValue.lo = N3.frac (1543372222481) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G029082F03AtanValue.hi = N3.frac (1543372222483) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1543372222481 : Int) * 1099511627776 = (1543372222481 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G029082F03AtanPositive.lo) = q11EdgeS004G029082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1543372222483 : Int) * 1099511627776 = (1543372222483 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G029082F03AtanPositive.hi) = q11EdgeS004G029082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G029082F03 : EV := ⟨⟨((5569033578491 : Rat) / 1099511627776), ((5569033578499 : Rat) / 1099511627776)⟩, ⟨((3740143338831 : Rat) / 2199023255552), ((3740143338833 : Rat) / 2199023255552)⟩, ⟨((1543372222481 : Rat) / 1099511627776), ((1543372222483 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G029082F03AtU_exact : edge q11EdgeS004G029082F03U q11EdgeS004G029082Y = q11EdgeS004G029082F03 := by
  refine q11Edge082_exact q11EdgeS004G029082F03U q11EdgeS004G029082Y q11EdgeS004G029082F03LogArgument q11EdgeS004G029082F03AtanArgument q11EdgeS004G029082F03LogValue q11EdgeS004G029082F03AtanValue q11EdgeS004G029082F03
    q11EdgeS004G029082F03LogArgument_exact q11EdgeS004G029082F03AtanArgument_exact q11EdgeS004G029082F03LogValue_exact q11EdgeS004G029082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G029082F03U = N3.frac (2102961543573801164421) (389284149374231645000) := rfl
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
  have hInt18 : (0 : Int) * 389284149374231645000 ≤ (2102961543573801164421 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2102961543573801164421 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G029082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (77856829874846329 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77856829874846328 rfl
  have hInt22 : (0 : Int) * 77856829874846329 ≤ (70945732582500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70945732582500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G029082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G029082F03LogValue.lo = N3.frac (3740143338831) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G029082F03LogValue.hi = N3.frac (3740143338833) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3740143338831 : Int) * (2199023255552 : Int) = (3740143338831 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) = N3.frac (3740143338831) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3740143338833 : Int) * (2199023255552 : Int) = (3740143338833 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) = N3.frac (3740143338833) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G029082F03AtanValue.lo = N3.frac (1543372222481) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G029082F03AtanValue.hi = N3.frac (1543372222483) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3740143338831 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1541120083279 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) - (1 : Rat)) = N3.frac (1541120083279) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2102961543573801164421 : Int) * (1541120083279 : Int) * (856044897491713935566480343040000 : Int) = (3240916269164990837795078691816459 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) - (1 : Rat))) = N3.frac (3240916269164990837795078691816459) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (70945732582500000 : Int) * (1543372222481 : Int) * (2675140304661606048645251072 : Int) = (3421739780356116271474453125 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.lo) = N3.frac (3421739780356116271474453125) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3240916269164990837795078691816459 : Int) * 2675140304661606048645251072 + (3421739780356116271474453125 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (4335872998878948044666903691816459 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge57 : ((q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.lo)) = N3.frac (4335872998878948044666903691816459) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3740143338833 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1541120083281 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) - (1 : Rat)) = N3.frac (1541120083281) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (389284149374231645000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2102961543573801164421 : Int) * (1541120083281 : Int) * (856044897491713935566480343040000 : Int) = (3240916269169196760882226294145301 : Int) * 389284149374231645000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) - (1 : Rat))) = N3.frac (3240916269169196760882226294145301) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (77856829874846329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (70945732582500000 : Int) * (1543372222483 : Int) * (2675140304661606048645251072 : Int) = (3421739780360550379760859375 : Int) * 77856829874846329 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.hi) = N3.frac (3421739780360550379760859375) (2675140304661606048645251072) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2675140304661606048645251072 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (856044897491713935566480343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3240916269169196760882226294145301 : Int) * 2675140304661606048645251072 + (3421739780360550379760859375 : Int) * 856044897491713935566480343040000) * (856044897491713935566480343040000 : Int) = (4335872998884572882405701294145301 : Int) * 856044897491713935566480343040000 * 2675140304661606048645251072 := rfl
  have hBridge77 : ((q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.hi)) = N3.frac (4335872998884572882405701294145301) (856044897491713935566480343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5569033578491 : Int) * 856044897491713935566480343040000 ≤ (4335872998878948044666903691816459 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 157859161550609873078239765725184 rfl
  have hInt80 : (4335872998878948044666903691816459 : Int) * 1099511627776 < ((5569033578491 : Int)+1) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 698185735941104062488240577314815 rfl
  have hBridge81 : (rdn ((q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.lo))) = N3.frac (5569033578491) 1099511627776 := root129_rdn_cert (5569033578491 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (856044897491713935566480343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5569033578499 : Int)-1) * 856044897491713935566480343040000 < (4335872998884572882405701294145301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 350119377269839169703873217560575 rfl
  have hInt84 : (4335872998884572882405701294145301 : Int) * 1099511627776 ≤ (5569033578499 : Int) * 856044897491713935566480343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 505925520221874765862607125479424 rfl
  have hBridge85 : (rup ((q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.hi))) = N3.frac (5569033578499) 1099511627776 := root129_rup_cert (5569033578499 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G029082F03.g.lo = N3.frac (5569033578491) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5569033578491 : Int) * 1099511627776 = (5569033578491 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.lo))) = q11EdgeS004G029082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G029082F03.g.hi = N3.frac (5569033578499) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5569033578499 : Int) * 1099511627776 = (5569033578499 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G029082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G029082Y * q11EdgeS004G029082F03AtanValue.hi))) = q11EdgeS004G029082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G029082F03.l.lo = N3.frac (3740143338831) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3740143338831 : Int) * 2199023255552 = (3740143338831 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.lo) = q11EdgeS004G029082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G029082F03.l.hi = N3.frac (3740143338833) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3740143338833 : Int) * 2199023255552 = (3740143338833 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G029082F03LogValue.hi) = q11EdgeS004G029082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G029082F03.a.lo = N3.frac (1543372222481) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1543372222481 : Int) * 1099511627776 = (1543372222481 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G029082F03AtanValue.lo = q11EdgeS004G029082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G029082F03.a.hi = N3.frac (1543372222483) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1543372222483 : Int) * 1099511627776 = (1543372222483 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G029082F03AtanValue.hi = q11EdgeS004G029082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G029082F03_exact : edge (q11EdgeS004G029082X + frequencyEdge 3) q11EdgeS004G029082Y = q11EdgeS004G029082F03 := by
  rw [q11EdgeS004G029082F03U_exact]
  exact q11EdgeS004G029082F03AtU_exact

end Li2Lean.P0.Q11Data
end
