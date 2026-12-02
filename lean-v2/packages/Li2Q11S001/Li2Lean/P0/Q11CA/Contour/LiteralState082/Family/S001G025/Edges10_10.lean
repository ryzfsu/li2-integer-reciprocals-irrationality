/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G025.Coordinates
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
def q11EdgeS001G025082F01U : Rat := ((4887265530481688538829 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082F01LogArgument : Rat := ((23906079349505269924987725377179217040691241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082F01AtanArgument : Rat := ((4887265530481688538829 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082F01U_exact : q11EdgeS001G025082X + frequencyEdge 1 = q11EdgeS001G025082F01U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 2 + (3 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (4887265530481688538829 : Int) * 1253160120374639605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G025082X + frequencyEdge 1) = N3.frac (4887265530481688538829) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082F01U = N3.frac (4887265530481688538829) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (4887265530481688538829 : Int) * 1253160120374639605000 = (4887265530481688538829 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X + frequencyEdge 1) = q11EdgeS001G025082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082F01LogArgument_exact : q11EdgeS001G025082F01U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082F01LogArgument := by
  have hBridge1 : q11EdgeS001G025082F01U = N3.frac (4887265530481688538829) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (4887265530481688538829 : Int) * (4887265530481688538829 : Int) * (1570410287297381224857460033634556025000000 : Int) = (23885364365434460484262100377179217040691241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082F01U * q11EdgeS001G025082F01U) = N3.frac (23885364365434460484262100377179217040691241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01U ^ 2) = (q11EdgeS001G025082F01U * q11EdgeS001G025082F01U) := pow_two q11EdgeS001G025082F01U
  have hBridge8 : (q11EdgeS001G025082F01U ^ 2) = N3.frac (23885364365434460484262100377179217040691241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((23885364365434460484262100377179217040691241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (23906079349505269924987725377179217040691241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082F01U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (23906079349505269924987725377179217040691241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082F01LogArgument = N3.frac (23906079349505269924987725377179217040691241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23906079349505269924987725377179217040691241 : Int) * 1570410287297381224857460033634556025000000 = (23906079349505269924987725377179217040691241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082F01U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082F01AtanArgument_exact : q11EdgeS001G025082F01U / q11EdgeS001G025082Y = q11EdgeS001G025082F01AtanArgument := by
  have hBridge1 : q11EdgeS001G025082F01U = N3.frac (4887265530481688538829) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (4887265530481688538829 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (4887265530481688538829 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082F01U / q11EdgeS001G025082Y) = N3.frac (4887265530481688538829) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082F01AtanArgument = N3.frac (4887265530481688538829) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4887265530481688538829 : Int) * 143927009525000000000 = (4887265530481688538829 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082F01U / q11EdgeS001G025082Y) = q11EdgeS001G025082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082F01LogK : Int := 4
def q11EdgeS001G025082F01LogDown : Rat := ((1046104497019 : Rat) / 1099511627776)
def q11EdgeS001G025082F01LogUp : Rat := ((261526124255 : Rat) / 274877906944)
def q11EdgeS001G025082F01LogY : Rat := ((-53407130757 : Rat) / 2145616124795)
theorem q11EdgeS001G025082F01LogK_exact : logRed q11EdgeS001G025082F01LogArgument = q11EdgeS001G025082F01LogK := by
  have hBridge1 : q11EdgeS001G025082F01LogArgument = N3.frac (23906079349505269924987725377179217040691241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (167556542752802954778997605940461185782361 : Int) * 23906079349505269924987725377179217040691241 + (-2550683753779278543387038459367367820249793 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082F01LogArgument.num = (23906079349505269924987725377179217040691241 : Int) ∧ q11EdgeS001G025082F01LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (167556542752802954778997605940461185782361) (-2550683753779278543387038459367367820249793) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 23906079349505269924987725377179217040691241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (23906079349505269924987725377179217040691241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 23906079349505269924987725377179217040691241 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt13 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25126564596758099597719360538152896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23906079349505269924987725377179217040691241 : Int) * 1 * (25126564596758099597719360538152896400000000 : Int) = (23906079349505269924987725377179217040691241 : Int) * 1570410287297381224857460033634556025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082F01LogArgument / pow2z (4 : Int)) = N3.frac (23906079349505269924987725377179217040691241) (25126564596758099597719360538152896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25126564596758099597719360538152896400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25126564596758099597719360538152896399999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (23906079349505269924987725377179217040691241 : Int) * 3 ≤ (4 : Int) * 25126564596758099597719360538152896400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28788020338516588615914266021073934477926277 rfl
  have hBridge42 : (q11EdgeS001G025082F01LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25126564596758099597719360538152896400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25126564596758099597719360538152896399999999 rfl
  have hInt45 : (2 : Int) * 25126564596758099597719360538152896400000000 ≤ (23906079349505269924987725377179217040691241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21465108854999610579524455055231858322073723 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082F01LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G025082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082F01LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 23906079349505269924987725377179217040691241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082F01LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS001G025082F01LogDown_exact : rdn (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK) = q11EdgeS001G025082F01LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogArgument = N3.frac (23906079349505269924987725377179217040691241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25126564596758099597719360538152896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23906079349505269924987725377179217040691241 : Int) * 1 * (25126564596758099597719360538152896400000000 : Int) = (23906079349505269924987725377179217040691241 : Int) * 1570410287297381224857460033634556025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK) = N3.frac (23906079349505269924987725377179217040691241) (25126564596758099597719360538152896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25126564596758099597719360538152896400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1046104497019 : Int) * 25126564596758099597719360538152896400000000 ≤ (23906079349505269924987725377179217040691241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9714217826993450999231643847608188535510016 rfl
  have hInt18 : (23906079349505269924987725377179217040691241 : Int) * 1099511627776 < ((1046104497019 : Int)+1) * 25126564596758099597719360538152896400000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15412346769764648598487716690544707864489983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK)) = N3.frac (1046104497019) 1099511627776 := root129_rdn_cert (1046104497019 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F01LogDown = N3.frac (1046104497019) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046104497019 : Int) * 1099511627776 = (1046104497019 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK)) = q11EdgeS001G025082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F01LogUp_exact : rup (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK) = q11EdgeS001G025082F01LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hInt3 : ((2 : Int) ^ 4) = 16 := rfl
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F01LogK = pow2z (4 : Int) := by simp only [q11EdgeS001G025082F01LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F01LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogArgument = N3.frac (23906079349505269924987725377179217040691241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25126564596758099597719360538152896400000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (16 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23906079349505269924987725377179217040691241 : Int) * 1 * (25126564596758099597719360538152896400000000 : Int) = (23906079349505269924987725377179217040691241 : Int) * 1570410287297381224857460033634556025000000 * (16 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK) = N3.frac (23906079349505269924987725377179217040691241) (25126564596758099597719360538152896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25126564596758099597719360538152896400000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1046104497020 : Int)-1) * 25126564596758099597719360538152896400000000 < (23906079349505269924987725377179217040691241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9714217826993450999231643847608188535510015 rfl
  have hInt18 : (23906079349505269924987725377179217040691241 : Int) * 1099511627776 ≤ (1046104497020 : Int) * 25126564596758099597719360538152896400000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15412346769764648598487716690544707864489984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK)) = N3.frac (1046104497020) 1099511627776 := root129_rup_cert (1046104497020 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F01LogUp = N3.frac (261526124255) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1046104497020 : Int) * 274877906944 = (261526124255 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082F01LogArgument / pow2z q11EdgeS001G025082F01LogK)) = q11EdgeS001G025082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F01LogY_exact : logCoordinate q11EdgeS001G025082F01LogDown = q11EdgeS001G025082F01LogY := by
  have hBridge1 : q11EdgeS001G025082F01LogDown = N3.frac (1046104497019) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1046104497019 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-53407130757 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082F01LogDown - (1 : Rat)) = N3.frac (-53407130757) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1046104497019 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2145616124795 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082F01LogDown + (1 : Rat)) = N3.frac (2145616124795) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-53407130757 : Int) * 1099511627776 * (2145616124795 : Int) = (-53407130757 : Int) * 1099511627776 * (2145616124795 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082F01LogDown - (1 : Rat)) / (q11EdgeS001G025082F01LogDown + (1 : Rat))) = N3.frac (-53407130757) (2145616124795) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082F01LogDown = ((q11EdgeS001G025082F01LogDown - (1 : Rat)) / (q11EdgeS001G025082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082F01LogDown = N3.frac (-53407130757) (2145616124795) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt23 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-53407130757 : Int) * 2145616124795 = (-53407130757 : Int) * 2145616124795 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082F01LogDown = q11EdgeS001G025082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082F01LogH0 : Rat := ((159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068 : Rat) / 159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125)
def q11EdgeS001G025082F01LogH1 : Rat := ((34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221 : Rat) / 103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375)
def q11EdgeS001G025082F01LogH2 : Rat := ((1503228897270021773774824773047209096177066382211020808825742455475660646368 : Rat) / 7512818054588203974636304575035574894286459534634656484284336867391821203125)
def q11EdgeS001G025082F01LogH3 : Rat := ((233243806981705147970232756828835948278278203425607 : Rat) / 1631919840636818294585380371011975130835986427248125)
def q11EdgeS001G025082F01LogH4 : Rat := ((50666024999324700810249716 : Rat) / 455763186943050988365410475)
def q11EdgeS001G025082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F01LogP1 : Rat := ((2852321615695295393049 : Rat) / 4603668554980313013792025)
def q11EdgeS001G025082F01LogP2 : Rat := ((8135738599362620382290602591865163397516401 : Rat) / 21193764164114523306303641181973702997869953600625)
def q11EdgeS001G025082F01LogP3 : Rat := ((23205743066608568906634802863735351892292814803794389263718896649 : Rat) / 97569065644002649021250708766695777847876097852398136159536842433660015625)
def q11EdgeS001G025082F01LogP4 : Rat := ((66190242557158852083103076624866289283061449856322779095432129895592104096015063992801 : Rat) / 449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625)
def q11EdgeS001G025082F01LogP5 : Rat := ((188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249 : Rat) / 2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625)
def q11EdgeS001G025082F01LogP6 : Rat := ((538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201 : Rat) / 9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625)
theorem q11EdgeS001G025082F01LogH6_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 6 0 = q11EdgeS001G025082F01LogH6 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082F01LogH5_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 5 1 = q11EdgeS001G025082F01LogH5 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2852321615695295393049 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4603668554980313013792025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH6)) = q11EdgeS001G025082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 5 0 q11EdgeS001G025082F01LogH6 q11EdgeS001G025082F01LogH5 q11EdgeS001G025082F01LogH6_exact hBridge32
theorem q11EdgeS001G025082F01LogH4_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 4 2 = q11EdgeS001G025082F01LogH4 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH4 = N3.frac (50666024999324700810249716) (455763186943050988365410475) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50640354104783443151712275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2852321615695295393049 : Int) * (1 : Int) * (50640354104783443151712275 : Int) = (2852321615695295393049 : Int) * 4603668554980313013792025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH5) = N3.frac (2852321615695295393049) (50640354104783443151712275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50640354104783443151712275 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (455763186943050988365410475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50640354104783443151712275 + (2852321615695295393049 : Int) * 9) * (455763186943050988365410475 : Int) = (50666024999324700810249716 : Int) * 9 * 50640354104783443151712275 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH5)) = N3.frac (50666024999324700810249716) (455763186943050988365410475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455763186943050988365410475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (455763186943050988365410475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50666024999324700810249716 : Int) * 455763186943050988365410475 = (50666024999324700810249716 : Int) * 455763186943050988365410475 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH5)) = q11EdgeS001G025082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 4 1 q11EdgeS001G025082F01LogH5 q11EdgeS001G025082F01LogH4 q11EdgeS001G025082F01LogH5_exact hBridge32
theorem q11EdgeS001G025082F01LogH3_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 3 3 = q11EdgeS001G025082F01LogH3 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH3 = N3.frac (233243806981705147970232756828835948278278203425607) (1631919840636818294585380371011975130835986427248125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F01LogH4 = N3.frac (50666024999324700810249716) (455763186943050988365410475) := rfl
  have hInt19 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (455763186943050988365410475 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (233131405805259756369340053001710732976569489606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2852321615695295393049 : Int) * (50666024999324700810249716 : Int) * (233131405805259756369340053001710732976569489606875 : Int) = (16057310920770228698957689589316471672673402676 : Int) * 4603668554980313013792025 * 455763186943050988365410475 := rfl
  have hBridge23 : ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH4) = N3.frac (16057310920770228698957689589316471672673402676) (233131405805259756369340053001710732976569489606875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (233131405805259756369340053001710732976569489606875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1631919840636818294585380371011975130835986427248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 233131405805259756369340053001710732976569489606875 + (16057310920770228698957689589316471672673402676 : Int) * 7) * (1631919840636818294585380371011975130835986427248125 : Int) = (233243806981705147970232756828835948278278203425607 : Int) * 7 * 233131405805259756369340053001710732976569489606875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH4)) = N3.frac (233243806981705147970232756828835948278278203425607) (1631919840636818294585380371011975130835986427248125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1631919840636818294585380371011975130835986427248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1631919840636818294585380371011975130835986427248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (233243806981705147970232756828835948278278203425607 : Int) * 1631919840636818294585380371011975130835986427248125 = (233243806981705147970232756828835948278278203425607 : Int) * 1631919840636818294585380371011975130835986427248125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH4)) = q11EdgeS001G025082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 3 2 q11EdgeS001G025082F01LogH4 q11EdgeS001G025082F01LogH3 q11EdgeS001G025082F01LogH4_exact hBridge32
theorem q11EdgeS001G025082F01LogH2_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 2 4 = q11EdgeS001G025082F01LogH2 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH2 = N3.frac (1503228897270021773774824773047209096177066382211020808825742455475660646368) (7512818054588203974636304575035574894286459534634656484284336867391821203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F01LogH3 = N3.frac (233243806981705147970232756828835948278278203425607) (1631919840636818294585380371011975130835986427248125) := rfl
  have hInt19 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1631919840636818294585380371011975130835986427248125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2852321615695295393049 : Int) * (233243806981705147970232756828835948278278203425607 : Int) * (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) = (665286352380978847563858040094117319774475284089511968875081997296405743 : Int) * 4603668554980313013792025 * 1631919840636818294585380371011975130835986427248125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH3) = N3.frac (665286352380978847563858040094117319774475284089511968875081997296405743) (7512818054588203974636304575035574894286459534634656484284336867391821203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7512818054588203974636304575035574894286459534634656484284336867391821203125 + (665286352380978847563858040094117319774475284089511968875081997296405743 : Int) * 5) * (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) = (1503228897270021773774824773047209096177066382211020808825742455475660646368 : Int) * 5 * 7512818054588203974636304575035574894286459534634656484284336867391821203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH3)) = N3.frac (1503228897270021773774824773047209096177066382211020808825742455475660646368) (7512818054588203974636304575035574894286459534634656484284336867391821203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1503228897270021773774824773047209096177066382211020808825742455475660646368 : Int) * 7512818054588203974636304575035574894286459534634656484284336867391821203125 = (1503228897270021773774824773047209096177066382211020808825742455475660646368 : Int) * 7512818054588203974636304575035574894286459534634656484284336867391821203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH3)) = q11EdgeS001G025082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 2 3 q11EdgeS001G025082F01LogH3 q11EdgeS001G025082F01LogH2 q11EdgeS001G025082F01LogH3_exact hBridge32
theorem q11EdgeS001G025082F01LogH1_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 1 5 = q11EdgeS001G025082F01LogH1 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH1 = N3.frac (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221) (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F01LogH2 = N3.frac (1503228897270021773774824773047209096177066382211020808825742455475660646368) (7512818054588203974636304575035574894286459534634656484284336867391821203125) := rfl
  have hInt19 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7512818054588203974636304575035574894286459534634656484284336867391821203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34586524237196083366535469391177123142288576165438708772439507896402374494762168633838760954030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2852321615695295393049 : Int) * (1503228897270021773774824773047209096177066382211020808825742455475660646368 : Int) * (34586524237196083366535469391177123142288576165438708772439507896402374494762168633838760954030078125 : Int) = (4287692277021085723828547475281578871447421779229267557747624149108414456769513495689379954296032 : Int) * 4603668554980313013792025 * 7512818054588203974636304575035574894286459534634656484284336867391821203125 := rfl
  have hBridge23 : ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH2) = N3.frac (4287692277021085723828547475281578871447421779229267557747624149108414456769513495689379954296032) (34586524237196083366535469391177123142288576165438708772439507896402374494762168633838760954030078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (34586524237196083366535469391177123142288576165438708772439507896402374494762168633838760954030078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 34586524237196083366535469391177123142288576165438708772439507896402374494762168633838760954030078125 + (4287692277021085723828547475281578871447421779229267557747624149108414456769513495689379954296032 : Int) * 3) * (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 : Int) = (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221 : Int) * 3 * 34586524237196083366535469391177123142288576165438708772439507896402374494762168633838760954030078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH2)) = N3.frac (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221) (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221 : Int) * 103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 = (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221 : Int) * 103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH2)) = q11EdgeS001G025082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 1 4 q11EdgeS001G025082F01LogH2 q11EdgeS001G025082F01LogH1 q11EdgeS001G025082F01LogH2_exact hBridge32
theorem q11EdgeS001G025082F01LogH0_exact : hsum (q11EdgeS001G025082F01LogY ^ 2) 0 6 = q11EdgeS001G025082F01LogH0 := by
  have hBridge1 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt2 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge6 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge8 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F01LogH0 = N3.frac (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068) (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F01LogH1 = N3.frac (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221) (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375) := rfl
  have hInt19 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (2852321615695295393049 : Int) * (34599387314027146623706955033602967878902918430776396575112750768849699738132477174325829093892966221 : Int) * (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) = (32896193441871072537778236190321692403543147093553374562748643678340928248884677767618046155820556760018092129722225065943 : Int) * 4603668554980313013792025 * 103759572711588250099606408173531369426865728496316126317318523689207123484286505901516282862090234375 := rfl
  have hBridge23 : ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH1) = N3.frac (32896193441871072537778236190321692403543147093553374562748643678340928248884677767618046155820556760018092129722225065943) (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 + (32896193441871072537778236190321692403543147093553374562748643678340928248884677767618046155820556760018092129722225065943 : Int) * 1) * (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) = (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068 : Int) * 1 * 159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH1)) = N3.frac (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068) (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068 : Int) * 159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 = (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068 : Int) * 159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F01LogY ^ 2) * q11EdgeS001G025082F01LogH1)) = q11EdgeS001G025082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 0 5 q11EdgeS001G025082F01LogH1 q11EdgeS001G025082F01LogH0 q11EdgeS001G025082F01LogH1_exact hBridge32
theorem q11EdgeS001G025082F01LogP0_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F01LogP0 := by
  have hBridge1 : q11EdgeS001G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082F01LogP1_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F01LogP1 := by
  have hBridge1 : q11EdgeS001G025082F01LogP1 = N3.frac (2852321615695295393049) (4603668554980313013792025) := rfl
  have hBridge2 : q11EdgeS001G025082F01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt4 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge8 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge10 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (2852321615695295393049 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 1 * 4603668554980313013792025 := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogP0 * (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2852321615695295393049 : Int) * 4603668554980313013792025 = (2852321615695295393049 : Int) * 4603668554980313013792025 := rfl
  have hBridge19 : (q11EdgeS001G025082F01LogP0 * (q11EdgeS001G025082F01LogY ^ 2)) = q11EdgeS001G025082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 0 q11EdgeS001G025082F01LogP0 q11EdgeS001G025082F01LogP1 q11EdgeS001G025082F01LogP0_exact hBridge19
theorem q11EdgeS001G025082F01LogP2_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F01LogP2 := by
  have hBridge1 : q11EdgeS001G025082F01LogP2 = N3.frac (8135738599362620382290602591865163397516401) (21193764164114523306303641181973702997869953600625) := rfl
  have hBridge2 : q11EdgeS001G025082F01LogP1 = N3.frac (2852321615695295393049) (4603668554980313013792025) := rfl
  have hBridge3 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt4 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge8 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge10 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge9.trans hBridge8
  have hInt11 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21193764164114523306303641181973702997869953600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2852321615695295393049 : Int) * (2852321615695295393049 : Int) * (21193764164114523306303641181973702997869953600625 : Int) = (8135738599362620382290602591865163397516401 : Int) * 4603668554980313013792025 * 4603668554980313013792025 := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogP1 * (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (8135738599362620382290602591865163397516401) (21193764164114523306303641181973702997869953600625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21193764164114523306303641181973702997869953600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21193764164114523306303641181973702997869953600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8135738599362620382290602591865163397516401 : Int) * 21193764164114523306303641181973702997869953600625 = (8135738599362620382290602591865163397516401 : Int) * 21193764164114523306303641181973702997869953600625 := rfl
  have hBridge19 : (q11EdgeS001G025082F01LogP1 * (q11EdgeS001G025082F01LogY ^ 2)) = q11EdgeS001G025082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 1 q11EdgeS001G025082F01LogP1 q11EdgeS001G025082F01LogP2 q11EdgeS001G025082F01LogP1_exact hBridge19
theorem q11EdgeS001G025082F01LogP3_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F01LogP3 := by
  have hBridge1 : q11EdgeS001G025082F01LogP3 = N3.frac (23205743066608568906634802863735351892292814803794389263718896649) (97569065644002649021250708766695777847876097852398136159536842433660015625) := rfl
  have hBridge2 : q11EdgeS001G025082F01LogP2 = N3.frac (8135738599362620382290602591865163397516401) (21193764164114523306303641181973702997869953600625) := rfl
  have hBridge3 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt4 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge8 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge10 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge9.trans hBridge8
  have hInt11 : (21193764164114523306303641181973702997869953600625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (97569065644002649021250708766695777847876097852398136159536842433660015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8135738599362620382290602591865163397516401 : Int) * (2852321615695295393049 : Int) * (97569065644002649021250708766695777847876097852398136159536842433660015625 : Int) = (23205743066608568906634802863735351892292814803794389263718896649 : Int) * 21193764164114523306303641181973702997869953600625 * 4603668554980313013792025 := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogP2 * (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (23205743066608568906634802863735351892292814803794389263718896649) (97569065644002649021250708766695777847876097852398136159536842433660015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (97569065644002649021250708766695777847876097852398136159536842433660015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (97569065644002649021250708766695777847876097852398136159536842433660015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (23205743066608568906634802863735351892292814803794389263718896649 : Int) * 97569065644002649021250708766695777847876097852398136159536842433660015625 = (23205743066608568906634802863735351892292814803794389263718896649 : Int) * 97569065644002649021250708766695777847876097852398136159536842433660015625 := rfl
  have hBridge19 : (q11EdgeS001G025082F01LogP2 * (q11EdgeS001G025082F01LogY ^ 2)) = q11EdgeS001G025082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 2 q11EdgeS001G025082F01LogP2 q11EdgeS001G025082F01LogP3 q11EdgeS001G025082F01LogP2_exact hBridge19
theorem q11EdgeS001G025082F01LogP4_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F01LogP4 := by
  have hBridge1 : q11EdgeS001G025082F01LogP4 = N3.frac (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801) (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625) := rfl
  have hBridge2 : q11EdgeS001G025082F01LogP3 = N3.frac (23205743066608568906634802863735351892292814803794389263718896649) (97569065644002649021250708766695777847876097852398136159536842433660015625) := rfl
  have hBridge3 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt4 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge8 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge10 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge9.trans hBridge8
  have hInt11 : (97569065644002649021250708766695777847876097852398136159536842433660015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (23205743066608568906634802863735351892292814803794389263718896649 : Int) * (2852321615695295393049 : Int) * (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 : Int) = (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801 : Int) * 97569065644002649021250708766695777847876097852398136159536842433660015625 * 4603668554980313013792025 := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogP3 * (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801) (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801 : Int) * 449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 = (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801 : Int) * 449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 := rfl
  have hBridge19 : (q11EdgeS001G025082F01LogP3 * (q11EdgeS001G025082F01LogY ^ 2)) = q11EdgeS001G025082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 3 q11EdgeS001G025082F01LogP3 q11EdgeS001G025082F01LogP4 q11EdgeS001G025082F01LogP3_exact hBridge19
theorem q11EdgeS001G025082F01LogP5_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F01LogP5 := by
  have hBridge1 : q11EdgeS001G025082F01LogP5 = N3.frac (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249) (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625) := rfl
  have hBridge2 : q11EdgeS001G025082F01LogP4 = N3.frac (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801) (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625) := rfl
  have hBridge3 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt4 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge8 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge10 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge9.trans hBridge8
  have hInt11 : (449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66190242557158852083103076624866289283061449856322779095432129895592104096015063992801 : Int) * (2852321615695295393049 : Int) * (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 : Int) = (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249 : Int) * 449175639444104978786174927158144456393358132018684529512201401251978889542365826413490402000390625 * 4603668554980313013792025 := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogP4 * (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249) (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249 : Int) * 2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 = (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249 : Int) * 2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 := rfl
  have hBridge19 : (q11EdgeS001G025082F01LogP4 * (q11EdgeS001G025082F01LogY ^ 2)) = q11EdgeS001G025082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 4 q11EdgeS001G025082F01LogP4 q11EdgeS001G025082F01LogP5 q11EdgeS001G025082F01LogP4_exact hBridge19
theorem q11EdgeS001G025082F01LogP6_exact : (q11EdgeS001G025082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F01LogP6 := by
  have hBridge1 : q11EdgeS001G025082F01LogP6 = N3.frac (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201) (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625) := rfl
  have hBridge2 : q11EdgeS001G025082F01LogP5 = N3.frac (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249) (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625) := rfl
  have hBridge3 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hInt4 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge8 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge10 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge9.trans hBridge8
  have hInt11 : (2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (188795859593898837500011092637958169480386597732564454426642963135655535172652737742294213447114458601440249 : Int) * (2852321615695295393049 : Int) * (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 : Int) = (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201 : Int) * 2067855766972000856338161134774083690298103403053247895623844428193163634469079718070277779499453069525635146415062509765625 * 4603668554980313013792025 := rfl
  have hBridge15 : (q11EdgeS001G025082F01LogP5 * (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201) (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201 : Int) * 9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 = (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201 : Int) * 9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 := rfl
  have hBridge19 : (q11EdgeS001G025082F01LogP5 * (q11EdgeS001G025082F01LogY ^ 2)) = q11EdgeS001G025082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01LogY ^ 2) 5 q11EdgeS001G025082F01LogP5 q11EdgeS001G025082F01LogP6 q11EdgeS001G025082F01LogP5_exact hBridge19
def q11EdgeS001G025082F01LogPositive : QI := ⟨((2993745727889 : Rat) / 1099511627776), ((2993745727891 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082F01LogPositive_exact : logPos q11EdgeS001G025082F01LogArgument q11EdgeS001G025082F01LogK = q11EdgeS001G025082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082F01LogArgument q11EdgeS001G025082F01LogK q11EdgeS001G025082F01LogDown q11EdgeS001G025082F01LogUp q11EdgeS001G025082F01LogY q11EdgeS001G025082F01LogH0 q11EdgeS001G025082F01LogP6 q11EdgeS001G025082F01LogPositive
    q11EdgeS001G025082F01LogDown_exact q11EdgeS001G025082F01LogUp_exact q11EdgeS001G025082F01LogY_exact q11EdgeS001G025082F01LogH0_exact q11EdgeS001G025082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01LogDown = N3.frac (1046104497019) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082F01LogUp = N3.frac (261526124255) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082F01LogY = N3.frac (-53407130757) (2145616124795) := rfl
  have hBridge7 : q11EdgeS001G025082F01LogH0 = N3.frac (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068) (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125) := rfl
  have hBridge8 : q11EdgeS001G025082F01LogP6 = N3.frac (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201) (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1046104497019 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1046104497018 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2145616124795 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2145616124794 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-53407130757 : Int) * 1 < (0 : Int) * 2145616124795 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53407130756 rfl
  have hBridge16 : q11EdgeS001G025082F01LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082F01LogY) = N3.frac (53407130757) (2145616124795) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-53407130757) (2145616124795))
  have hInt18 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-53407130757 : Int) * (159257790250285937010576185613794765845357505182193641337598769614551940782368022969179007067613706910233924366089535477019068 : Int) * (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) = (-8505501627967900794562108036986239362465205920676720911011097869206693991332049882810522611399472384920337660076992157990547733258274476 : Int) * 2145616124795 * 159224894056844065938038407377604444152953962035100087963036020970873599854119138291411389021457886353473906273959813251953125 := rfl
  have hBridge22 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0) = N3.frac (-8505501627967900794562108036986239362465205920676720911011097869206693991332049882810522611399472384920337660076992157990547733258274476) (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-8505501627967900794562108036986239362465205920676720911011097869206693991332049882810522611399472384920337660076992157990547733258274476 : Int) * (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) = (-17011003255935801589124216073972478724930411841353441822022195738413387982664099765621045222798944769840675320153984315981095466516548952 : Int) * 1 * 341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) = N3.frac (-17011003255935801589124216073972478724930411841353441822022195738413387982664099765621045222798944769840675320153984315981095466516548952) (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20425670251148027059740270449270835133198497569885798814082137299562850160322727626483544998567547230354926045527147419118261428127912241534559377802342529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53407130757 : Int) * (538506511273451667727017912012929849472309086974589538308731410166777427158345793585414114069142601657620441021861371765943429201 : Int) * (20425670251148027059740270449270835133198497569885798814082137299562850160322727626483544998567547230354926045527147419118261428127912241534559377802342529296875 : Int) = (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * 2145616124795 * 9519722570643698059792605516295846846340766651996361174691204998459147572358430555147427996875615375846612449175037296664212977027321651875244140625 := rfl
  have hBridge32 : ((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) = N3.frac (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157) (20425670251148027059740270449270835133198497569885798814082137299562850160322727626483544998567547230354926045527147419118261428127912241534559377802342529296875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2145616124795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-53407130757 : Int) * (-53407130757 : Int) * (4603668554980313013792025 : Int) = (2852321615695295393049 : Int) * 2145616124795 * 2145616124795 := rfl
  have hBridge37 : (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) = N3.frac (2852321615695295393049) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082F01LogY ^ 2) = (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogY) := pow_two q11EdgeS001G025082F01LogY
  have hBridge39 : (q11EdgeS001G025082F01LogY ^ 2) = N3.frac (2852321615695295393049) (4603668554980313013792025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4603668554980313013792025 - (2852321615695295393049 : Int) * 1) * (4603668554980313013792025 : Int) = (4600816233364617718398976 : Int) * 1 * 4603668554980313013792025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2)) = N3.frac (4600816233364617718398976) (4603668554980313013792025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (20425670251148027059740270449270835133198497569885798814082137299562850160322727626483544998567547230354926045527147419118261428127912241534559377802342529296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4603668554980313013792025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (20413015000215727261645178012149907359289166853779176521085309692865344840064795464874957161981608550889464753544900300743323089411249089215757864140800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4600816233364617718398976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * 4603668554980313013792025 * (20413015000215727261645178012149907359289166853779176521085309692865344840064795464874957161981608550889464753544900300743323089411249089215757864140800000000000 : Int) = (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * 20425670251148027059740270449270835133198497569885798814082137299562850160322727626483544998567547230354926045527147419118261428127912241534559377802342529296875 * (4600816233364617718398976 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))) = N3.frac (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157) (20413015000215727261645178012149907359289166853779176521085309692865344840064795464874957161981608550889464753544900300743323089411249089215757864140800000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (20413015000215727261645178012149907359289166853779176521085309692865344840064795464874957161981608550889464753544900300743323089411249089215757864140800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * (10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 : Int) = (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * 1 * 20413015000215727261645178012149907359289166853779176521085309692865344840064795464874957161981608550889464753544900300743323089411249089215757864140800000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2)))) = N3.frac (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157) (10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS001G025082F01LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS001G025082F01LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082F01LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082F01LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((261526124255 : Int) * 1099511627776 - (1046104497019 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G025082F01LogUp - q11EdgeS001G025082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1046104497019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1046104497019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1046104497019 : Int) = (1 : Int) * 1099511627776 * (1046104497019 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082F01LogUp - q11EdgeS001G025082F01LogDown) / q11EdgeS001G025082F01LogDown) = N3.frac (1) (1046104497019) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (157180215501661099914667870693554286666526584774099659212356884635063155268498925079537170147258385841848878602295732315723587788466617986961335553884160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-17011003255935801589124216073972478724930411841353441822022195738413387982664099765621045222798944769840675320153984315981095466516548952 : Int) * 10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 - (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * 341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375) * (157180215501661099914667870693554286666526584774099659212356884635063155268498925079537170147258385841848878602295732315723587788466617986961335553884160000000000 : Int) = (-7826449992572780275639580703130547425251671885660882846533025560725382616240509139668342019766947880059652287971063503680222956513272616261941467227406614208733 : Int) * 341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 * 10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) = N3.frac (-7826449992572780275639580703130547425251671885660882846533025560725382616240509139668342019766947880059652287971063503680222956513272616261941467227406614208733) (157180215501661099914667870693554286666526584774099659212356884635063155268498925079537170147258385841848878602295732315723587788466617986961335553884160000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082F01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (157180215501661099914667870693554286666526584774099659212356884635063155268498925079537170147258385841848878602295732315723587788466617986961335553884160000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7826449992572780275639580703130547425251671885660882846533025560725382616240509139668342019766947880059652287971063503680222956513272616261941467227406614208733 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 157180215501661099914667870693554286666526584774099659212356884635063155268498925079537170147258385841848878602295732315723587788466617986961335553884160000000000) * (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 : Int) = (20896955218093321495302489160400471538240700409132390843430166811221765589650909584209242969649207027514401451525957980678822873827383774646942244938729415127313632299831 : Int) * 157180215501661099914667870693554286666526584774099659212356884635063155268498925079537170147258385841848878602295732315723587788466617986961335553884160000000000 * 250000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogK : Rat) * L2.lo)) = N3.frac (20896955218093321495302489160400471538240700409132390843430166811221765589650909584209242969649207027514401451525957980678822873827383774646942244938729415127313632299831) (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-17011003255935801589124216073972478724930411841353441822022195738413387982664099765621045222798944769840675320153984315981095466516548952 : Int) * 10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 + (28760087661077127801016562608555665545435938858771189008858679057570081229561816741837143438084012265607699839130556977431128722802779035157 : Int) * 341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375) * (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 : Int) = (-39132249962863901373768850015846859444901808786586841738667993219376149973838309123475917589482219622055341350390379629497529007340257306785313512825405099629487 : Int) * 341635500157140191205565424221409185733831076273793002505212972518522166884766582819062801943348677219032196365684692129217551027490234375 * 10206507500107863630822589006074953679644583426889588260542654846432672420032397732437478580990804275444732376772450150371661544705624544607878932070400000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) = N3.frac (-39132249962863901373768850015846859444901808786586841738667993219376149973838309123475917589482219622055341350390379629497529007340257306785313512825405099629487) (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1046104497019 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39132249962863901373768850015846859444901808786586841738667993219376149973838309123475917589482219622055341350390379629497529007340257306785313512825405099629487 : Int) * 1046104497019 + (1 : Int) * 785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000) * (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 : Int) = (-39132249962112636964001159785003933206069517604117315091175168905707779651159525399433100732495825909560335749939510631270756112956734497066385254982205099629487 : Int) * 785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 * 1046104497019 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogUp - q11EdgeS001G025082F01LogDown) / q11EdgeS001G025082F01LogDown)) = N3.frac (-39132249962112636964001159785003933206069517604117315091175168905707779651159525399433100732495825909560335749939510631270756112956734497066385254982205099629487) (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082F01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39132249962112636964001159785003933206069517604117315091175168905707779651159525399433100732495825909560335749939510631270756112956734497066385254982205099629487 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000) * (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 : Int) = (20896955218100658061878078496735256947600878136066552805098335664672948466743586908346058130505739175876986110635928435795691391812301189007858200377441918361233600181449 : Int) * 785901077508305499573339353467771433332632923870498296061784423175315776342494625397685850736291929209244393011478661578617938942333089934806677769420800000000000 * 125000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogUp - q11EdgeS001G025082F01LogDown) / q11EdgeS001G025082F01LogDown)) + ((q11EdgeS001G025082F01LogK : Rat) * L2.hi)) = N3.frac (20896955218100658061878078496735256947600878136066552805098335664672948466743586908346058130505739175876986110635928435795691391812301189007858200377441918361233600181449) (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (2993745727889 : Int) * 7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 ≤ (20896955218093321495302489160400471538240700409132390843430166811221765589650909584209242969649207027514401451525957980678822873827383774646942244938729415127313632299831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7071896335774318418802728225905300937050672413913019161649615861382516754921531501139952458440698079319288377084680829037447372226280799730476983557050128062313299705856 rfl
  have hInt115 : (20896955218093321495302489160400471538240700409132390843430166811221765589650909584209242969649207027514401451525957980678822873827383774646942244938729415127313632299831 : Int) * 1099511627776 < ((2993745727889 : Int)+1) * 7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 602918874267727475468163897803404466588320983259815760828747646188926373423142575009323427655902791864738898418040475441243437757440781664119479034949871937686700294143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogK : Rat) * L2.lo))) = N3.frac (2993745727889) 1099511627776 := root129_rdn_cert (2993745727889 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((2993745727891 : Int)-1) * 7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 < (20896955218100658061878078496735256947600878136066552805098335664672948466743586908346058130505739175876986110635928435795691391812301189007858200377441918361233600181449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7463721383545497864499283239460114747451735472929836662504932898639660698170469066791617420963888800744943598397612049924034243142340137084945157376058110889758948327423 rfl
  have hInt119 : (20896955218100658061878078496735256947600878136066552805098335664672948466743586908346058130505739175876986110635928435795691391812301189007858200377441918361233600181449 : Int) * 1099511627776 ≤ (2993745727891 : Int) * 7674815210042045894270892123708705403638993397172834922478363507571443128344674076149275886096600871184027275502721304478690809983721581394596462592000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211093826496548029771608884248590656187257924242998259973430608931782430174205009357658465132712070439083677105109254554656566841381444309651305215941889110241051672576 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogUp - q11EdgeS001G025082F01LogDown) / q11EdgeS001G025082F01LogDown)) + ((q11EdgeS001G025082F01LogK : Rat) * L2.hi))) = N3.frac (2993745727891) 1099511627776 := root129_rup_cert (2993745727891 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082F01LogPositive.lo = N3.frac (2993745727889) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G025082F01LogPositive.hi = N3.frac (2993745727891) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (2993745727889 : Int) * 1099511627776 = (2993745727889 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogK : Rat) * L2.lo))) = q11EdgeS001G025082F01LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (2993745727891 : Int) * 1099511627776 = (2993745727891 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082F01LogY * q11EdgeS001G025082F01LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F01LogY) * q11EdgeS001G025082F01LogP6) / ((1 : Rat) - (q11EdgeS001G025082F01LogY ^ 2))))) + ((q11EdgeS001G025082F01LogUp - q11EdgeS001G025082F01LogDown) / q11EdgeS001G025082F01LogDown)) + ((q11EdgeS001G025082F01LogK : Rat) * L2.hi))) = q11EdgeS001G025082F01LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082F01LogValue : QI := ⟨((2993745727889 : Rat) / 1099511627776), ((2993745727891 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082F01LogValue_exact : logI q11EdgeS001G025082F01LogArgument = q11EdgeS001G025082F01LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082F01LogArgument q11EdgeS001G025082F01LogK q11EdgeS001G025082F01LogPositive q11EdgeS001G025082F01LogValue q11EdgeS001G025082F01LogK_exact q11EdgeS001G025082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01LogArgument = N3.frac (23906079349505269924987725377179217040691241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (23906079349505269924987725377179217040691241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23906079349505269924987725377179217040691240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F01LogPositive.lo = N3.frac (2993745727889) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082F01LogPositive.hi = N3.frac (2993745727891) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082F01LogValue.lo = N3.frac (2993745727889) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082F01LogValue.hi = N3.frac (2993745727891) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2993745727889 : Int) * 1099511627776 = (2993745727889 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082F01LogPositive.lo = q11EdgeS001G025082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2993745727891 : Int) * 1099511627776 = (2993745727891 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082F01LogPositive.hi = q11EdgeS001G025082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082F01AtanMagnitude : Rat := ((4887265530481688538829 : Rat) / 143927009525000000000)
def q11EdgeS001G025082F01AtanReduced : Rat := ((143927009525000000000 : Rat) / 4887265530481688538829)
def q11EdgeS001G025082F01AtanRatio : Rat := ((143927009525000000000 : Rat) / 4887265530481688538829)
def q11EdgeS001G025082F01AtanDown : Rat := ((16189975717 : Rat) / 549755813888)
def q11EdgeS001G025082F01AtanUp : Rat := ((32379951435 : Rat) / 1099511627776)
def q11EdgeS001G025082F01AtanIndex : Nat := 0
theorem q11EdgeS001G025082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082F01AtanArgument = q11EdgeS001G025082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082F01AtanArgument = N3.frac (4887265530481688538829) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (4887265530481688538829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887265530481688538829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082F01AtanMagnitude = N3.frac (4887265530481688538829) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4887265530481688538829 : Int) * 143927009525000000000 = (4887265530481688538829 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082F01AtanArgument = q11EdgeS001G025082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082F01AtanMagnitude = q11EdgeS001G025082F01AtanReduced := by
  have hBridge1 : q11EdgeS001G025082F01AtanMagnitude = N3.frac (4887265530481688538829) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (4887265530481688538829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4743338520956688538828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (4887265530481688538829 : Int) = (143927009525000000000 : Int) * 1 * (4887265530481688538829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082F01AtanMagnitude) = N3.frac (143927009525000000000) (4887265530481688538829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082F01AtanReduced = N3.frac (143927009525000000000) (4887265530481688538829) := rfl
  have hInt14 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 4887265530481688538829 = (143927009525000000000 : Int) * 4887265530481688538829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082F01AtanMagnitude) = q11EdgeS001G025082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082F01AtanIndex_exact : atIdx q11EdgeS001G025082F01AtanReduced = q11EdgeS001G025082F01AtanIndex := by
  have hBridge1 : q11EdgeS001G025082F01AtanReduced = N3.frac (143927009525000000000) (4887265530481688538829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (4887265530481688538829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4887265530481688538828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 4887265530481688538829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3735849454281688538828 rfl
  have hBridge13 : q11EdgeS001G025082F01AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082F01AtanIndex]
theorem q11EdgeS001G025082F01AtanRatio_exact : (q11EdgeS001G025082F01AtanReduced - (q11EdgeS001G025082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082F01AtanReduced * ((q11EdgeS001G025082F01AtanIndex : Rat) / 4)) = q11EdgeS001G025082F01AtanRatio := by
  have hBridge1 : q11EdgeS001G025082F01AtanReduced = N3.frac (143927009525000000000) (4887265530481688538829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082F01AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082F01AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082F01AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 4887265530481688538829) * (4887265530481688538829 : Int) = (143927009525000000000 : Int) * 4887265530481688538829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082F01AtanReduced - ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (4887265530481688538829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4887265530481688538829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082F01AtanReduced * ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082F01AtanReduced * ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (4887265530481688538829 : Int) = (143927009525000000000 : Int) * 4887265530481688538829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F01AtanReduced - ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F01AtanReduced * ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (4887265530481688538829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082F01AtanRatio = N3.frac (143927009525000000000) (4887265530481688538829) := rfl
  have hInt35 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (4887265530481688538829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 4887265530481688538829 = (143927009525000000000 : Int) * 4887265530481688538829 := rfl
  have hBridge38 : ((q11EdgeS001G025082F01AtanReduced - ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F01AtanReduced * ((q11EdgeS001G025082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082F01AtanDown_exact : rdn q11EdgeS001G025082F01AtanRatio = q11EdgeS001G025082F01AtanDown := by
  have hBridge1 : q11EdgeS001G025082F01AtanRatio = N3.frac (143927009525000000000) (4887265530481688538829) := rfl
  have hInt2 : 0 < (4887265530481688538829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (32379951434 : Int) * 4887265530481688538829 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1705285052802556769214 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((32379951434 : Int)+1) * 4887265530481688538829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3181980477679131769614 rfl
  have hBridge5 : (rdn q11EdgeS001G025082F01AtanRatio) = N3.frac (32379951434) 1099511627776 := root129_rdn_cert (32379951434 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32379951434 : Int) * 549755813888 = (16189975717 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082F01AtanRatio) = q11EdgeS001G025082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082F01AtanUp_exact : rup q11EdgeS001G025082F01AtanRatio = q11EdgeS001G025082F01AtanUp := by
  have hBridge1 : q11EdgeS001G025082F01AtanRatio = N3.frac (143927009525000000000) (4887265530481688538829) := rfl
  have hInt2 : 0 < (4887265530481688538829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((32379951435 : Int)-1) * 4887265530481688538829 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1705285052802556769213 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (32379951435 : Int) * 4887265530481688538829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3181980477679131769615 rfl
  have hBridge5 : (rup q11EdgeS001G025082F01AtanRatio) = N3.frac (32379951435) 1099511627776 := root129_rup_cert (32379951435 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F01AtanUp = N3.frac (32379951435) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (32379951435 : Int) * 1099511627776 = (32379951435 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082F01AtanRatio) = q11EdgeS001G025082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082F01AtanH0 : Rat := ((8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G025082F01AtanH1 : Rat := ((9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G025082F01AtanH2 : Rat := ((19119797263875335842941482463168204764149726128941723870601590293925637037 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G025082F01AtanH3 : Rat := ((9036945808433009059660591913044152507604044216655 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G025082F01AtanH4 : Rat := ((3322186966116776783465183 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G025082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F01AtanP1 : Rat := ((262115313717049664089 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G025082F01AtanP2 : Rat := ((68704437684987363792626410484147736199921 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G025082F01AtanP3 : Rat := ((18008485237553952224992960681831274105011685591876138398336969 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G025082F01AtanP4 : Rat := ((4720299757610311832180853122860454432520632339945717538585879494728295097680406241 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G025082F01AtanP5 : Rat := ((1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G025082F01AtanP6 : Rat := ((324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G025082F01AtanH6_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 6 0 = q11EdgeS001G025082F01AtanH6 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082F01AtanH5_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 5 1 = q11EdgeS001G025082F01AtanH5 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-262115313717049664089 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH6)) = q11EdgeS001G025082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F01AtanDown ^ 2) 5 0 q11EdgeS001G025082F01AtanH6 q11EdgeS001G025082F01AtanH5 q11EdgeS001G025082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_27a6bbf330045e48 : q11EdgeS001G025082F01AtanH4 = N3.frac (3322186966116776783465183) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanH4_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 4 2 = q11EdgeS001G025082F01AtanH4 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH4 = N3.frac (3322186966116776783465183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_27a6bbf330045e48
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-262115313717049664089 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-262115313717049664089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH5) = N3.frac (-262115313717049664089) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-262115313717049664089 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3322186966116776783465183 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH5)) = N3.frac (3322186966116776783465183) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3322186966116776783465183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3322186966116776783465183 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH5)) = q11EdgeS001G025082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F01AtanDown ^ 2) 4 1 q11EdgeS001G025082F01AtanH5 q11EdgeS001G025082F01AtanH4 q11EdgeS001G025082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d9eaf3dc5eff35ed : q11EdgeS001G025082F01AtanH3 = N3.frac (9036945808433009059660591913044152507604044216655) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanH3_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 3 3 = q11EdgeS001G025082F01AtanH3 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH3 = N3.frac (9036945808433009059660591913044152507604044216655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9eaf3dc5eff35ed
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F01AtanH4 = N3.frac (3322186966116776783465183) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_27a6bbf330045e48
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-262115313717049664089 : Int) * (3322186966116776783465183 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-870796078850392389243998483978382359576913287 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH4) = N3.frac (-870796078850392389243998483978382359576913287) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-870796078850392389243998483978382359576913287 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9036945808433009059660591913044152507604044216655 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH4)) = N3.frac (9036945808433009059660591913044152507604044216655) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9036945808433009059660591913044152507604044216655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9036945808433009059660591913044152507604044216655 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH4)) = q11EdgeS001G025082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F01AtanDown ^ 2) 3 2 q11EdgeS001G025082F01AtanH4 q11EdgeS001G025082F01AtanH3 q11EdgeS001G025082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_501846581a0e77ef : q11EdgeS001G025082F01AtanH2 = N3.frac (19119797263875335842941482463168204764149726128941723870601590293925637037) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanH2_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 2 4 = q11EdgeS001G025082F01AtanH2 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH2 = N3.frac (19119797263875335842941482463168204764149726128941723870601590293925637037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_501846581a0e77ef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F01AtanH3 = N3.frac (9036945808433009059660591913044152507604044216655) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d9eaf3dc5eff35ed
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-262115313717049664089 : Int) * (9036945808433009059660591913044152507604044216655 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-2368721885621395165532157412741958008949588382917532061785370889202295 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH3) = N3.frac (-2368721885621395165532157412741958008949588382917532061785370889202295) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-2368721885621395165532157412741958008949588382917532061785370889202295 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19119797263875335842941482463168204764149726128941723870601590293925637037 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH3)) = N3.frac (19119797263875335842941482463168204764149726128941723870601590293925637037) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19119797263875335842941482463168204764149726128941723870601590293925637037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19119797263875335842941482463168204764149726128941723870601590293925637037 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH3)) = q11EdgeS001G025082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F01AtanDown ^ 2) 2 3 q11EdgeS001G025082F01AtanH3 q11EdgeS001G025082F01AtanH2 q11EdgeS001G025082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_34b5efad1f41fca7 : q11EdgeS001G025082F01AtanH1 = N3.frac (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanH1_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 1 5 = q11EdgeS001G025082F01AtanH1 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH1 = N3.frac (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34b5efad1f41fca7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F01AtanH2 = N3.frac (19119797263875335842941482463168204764149726128941723870601590293925637037) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_501846581a0e77ef
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-262115313717049664089 : Int) * (19119797263875335842941482463168204764149726128941723870601590293925637037 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-5011591658027071452964316377070596625301642183990568901561316740661543573286228395526187264293 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH2) = N3.frac (-5011591658027071452964316377070596625301642183990568901561316740661543573286228395526187264293) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-5011591658027071452964316377070596625301642183990568901561316740661543573286228395526187264293 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH2)) = N3.frac (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH2)) = q11EdgeS001G025082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F01AtanDown ^ 2) 1 4 q11EdgeS001G025082F01AtanH2 q11EdgeS001G025082F01AtanH1 q11EdgeS001G025082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6d3c27ac0107c7fd : q11EdgeS001G025082F01AtanH0 = N3.frac (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanH0_exact : hsum (-q11EdgeS001G025082F01AtanDown ^ 2) 0 6 = q11EdgeS001G025082F01AtanH0 := by
  have hBridge1 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge8 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (-262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F01AtanH0 = N3.frac (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d3c27ac0107c7fd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F01AtanH1 = N3.frac (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_34b5efad1f41fca7
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-262115313717049664089 : Int) * (9631961168063266464352700022005088357929869152042313920507942812300993859851088128153384790906587 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-2524684523277343213184268601627172866130375200138992977409861014246884297602795722468582852331439953454660710127454243 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH1) = N3.frac (-2524684523277343213184268601627172866130375200138992977409861014246884297602795722468582852331439953454660710127454243) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-2524684523277343213184268601627172866130375200138992977409861014246884297602795722468582852331439953454660710127454243 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH1)) = N3.frac (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F01AtanDown ^ 2)) * q11EdgeS001G025082F01AtanH1)) = q11EdgeS001G025082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F01AtanDown ^ 2) 0 5 q11EdgeS001G025082F01AtanH1 q11EdgeS001G025082F01AtanH0 q11EdgeS001G025082F01AtanH1_exact hBridge33
theorem q11EdgeS001G025082F01AtanP0_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F01AtanP0 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_2b0757ac4207abb3 : q11EdgeS001G025082F01AtanP1 = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanP1_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F01AtanP1 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP1 = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2b0757ac4207abb3
  have hBridge2 : q11EdgeS001G025082F01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge10 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (262115313717049664089 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01AtanP0 * (q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (262115313717049664089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (262115313717049664089 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F01AtanP0 * (q11EdgeS001G025082F01AtanDown ^ 2)) = q11EdgeS001G025082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01AtanDown ^ 2) 0 q11EdgeS001G025082F01AtanP0 q11EdgeS001G025082F01AtanP1 q11EdgeS001G025082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3058607bad3c0513 : q11EdgeS001G025082F01AtanP2 = N3.frac (68704437684987363792626410484147736199921) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanP2_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F01AtanP2 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP2 = N3.frac (68704437684987363792626410484147736199921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3058607bad3c0513
  have hBridge2 : q11EdgeS001G025082F01AtanP1 = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_2b0757ac4207abb3
  have hBridge3 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge10 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (262115313717049664089 : Int) * (262115313717049664089 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (68704437684987363792626410484147736199921 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01AtanP1 * (q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (68704437684987363792626410484147736199921) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68704437684987363792626410484147736199921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (68704437684987363792626410484147736199921 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F01AtanP1 * (q11EdgeS001G025082F01AtanDown ^ 2)) = q11EdgeS001G025082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01AtanDown ^ 2) 1 q11EdgeS001G025082F01AtanP1 q11EdgeS001G025082F01AtanP2 q11EdgeS001G025082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_5db375bd2a3ca771 : q11EdgeS001G025082F01AtanP3 = N3.frac (18008485237553952224992960681831274105011685591876138398336969) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanP3_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F01AtanP3 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP3 = N3.frac (18008485237553952224992960681831274105011685591876138398336969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5db375bd2a3ca771
  have hBridge2 : q11EdgeS001G025082F01AtanP2 = N3.frac (68704437684987363792626410484147736199921) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_3058607bad3c0513
  have hBridge3 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge10 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68704437684987363792626410484147736199921 : Int) * (262115313717049664089 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (18008485237553952224992960681831274105011685591876138398336969 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01AtanP2 * (q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (18008485237553952224992960681831274105011685591876138398336969) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18008485237553952224992960681831274105011685591876138398336969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (18008485237553952224992960681831274105011685591876138398336969 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F01AtanP2 * (q11EdgeS001G025082F01AtanDown ^ 2)) = q11EdgeS001G025082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01AtanDown ^ 2) 2 q11EdgeS001G025082F01AtanP2 q11EdgeS001G025082F01AtanP3 q11EdgeS001G025082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7ccae0cf2b92de34 : q11EdgeS001G025082F01AtanP4 = N3.frac (4720299757610311832180853122860454432520632339945717538585879494728295097680406241) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanP4_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F01AtanP4 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP4 = N3.frac (4720299757610311832180853122860454432520632339945717538585879494728295097680406241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ccae0cf2b92de34
  have hBridge2 : q11EdgeS001G025082F01AtanP3 = N3.frac (18008485237553952224992960681831274105011685591876138398336969) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_5db375bd2a3ca771
  have hBridge3 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge10 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18008485237553952224992960681831274105011685591876138398336969 : Int) * (262115313717049664089 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (4720299757610311832180853122860454432520632339945717538585879494728295097680406241 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01AtanP3 * (q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (4720299757610311832180853122860454432520632339945717538585879494728295097680406241) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4720299757610311832180853122860454432520632339945717538585879494728295097680406241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (4720299757610311832180853122860454432520632339945717538585879494728295097680406241 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F01AtanP3 * (q11EdgeS001G025082F01AtanDown ^ 2)) = q11EdgeS001G025082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01AtanDown ^ 2) 3 q11EdgeS001G025082F01AtanP3 q11EdgeS001G025082F01AtanP4 q11EdgeS001G025082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0a54cc721b90423a : q11EdgeS001G025082F01AtanP5 = N3.frac (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanP5_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F01AtanP5 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP5 = N3.frac (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0a54cc721b90423a
  have hBridge2 : q11EdgeS001G025082F01AtanP4 = N3.frac (4720299757610311832180853122860454432520632339945717538585879494728295097680406241) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_7ccae0cf2b92de34
  have hBridge3 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge10 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4720299757610311832180853122860454432520632339945717538585879494728295097680406241 : Int) * (262115313717049664089 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01AtanP4 * (q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F01AtanP4 * (q11EdgeS001G025082F01AtanDown ^ 2)) = q11EdgeS001G025082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01AtanDown ^ 2) 4 q11EdgeS001G025082F01AtanP4 q11EdgeS001G025082F01AtanP5 q11EdgeS001G025082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_3a4516dc05fbcdef : q11EdgeS001G025082F01AtanP6 = N3.frac (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanP6_exact : (q11EdgeS001G025082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F01AtanP6 := by
  have hBridge1 : q11EdgeS001G025082F01AtanP6 = N3.frac (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a4516dc05fbcdef
  have hBridge2 : q11EdgeS001G025082F01AtanP5 = N3.frac (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_0a54cc721b90423a
  have hBridge3 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (16189975717 : Int) * (16189975717 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (262115313717049664089 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F01AtanDown ^ 2) = (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanDown) := pow_two q11EdgeS001G025082F01AtanDown
  have hBridge10 : (q11EdgeS001G025082F01AtanDown ^ 2) = N3.frac (262115313717049664089) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1237262851804540373513550009533418340946918422403604692555974198678069707258422301942269171186109179449 : Int) * (262115313717049664089 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F01AtanP5 * (q11EdgeS001G025082F01AtanDown ^ 2)) = N3.frac (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F01AtanP5 * (q11EdgeS001G025082F01AtanDown ^ 2)) = q11EdgeS001G025082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F01AtanDown ^ 2) 5 q11EdgeS001G025082F01AtanP5 q11EdgeS001G025082F01AtanP6 q11EdgeS001G025082F01AtanP5_exact hBridge19
def q11EdgeS001G025082F01AtanSeries : QI := ⟨((555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Rat) / (45045 * 2 ^ 507)), ((555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G025082F01AtanShifted : QI := ⟨((555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Rat) / (45045 * 2 ^ 507)), ((555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G025082F01AtanPositive : QI := ⟨((554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471 : Rat) / (859165191650390625 * 2 ^ 507)), ((554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G025082F01AtanValue : QI := ⟨((1694738230561 : Rat) / 1099511627776), ((1694738230563 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_cfb586cbf7e29329 : q11EdgeS001G025082F01AtanSeries.lo = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3de393c771351c8d : q11EdgeS001G025082F01AtanSeries.hi = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanSeries_exact : atser q11EdgeS001G025082F01AtanRatio = q11EdgeS001G025082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082F01AtanRatio q11EdgeS001G025082F01AtanDown q11EdgeS001G025082F01AtanUp q11EdgeS001G025082F01AtanH0 q11EdgeS001G025082F01AtanP6 q11EdgeS001G025082F01AtanSeries
    q11EdgeS001G025082F01AtanDown_exact q11EdgeS001G025082F01AtanUp_exact q11EdgeS001G025082F01AtanH0_exact q11EdgeS001G025082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01AtanDown = N3.frac (16189975717) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082F01AtanUp = N3.frac (32379951435) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F01AtanH0 = N3.frac (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_6d3c27ac0107c7fd
  have hBridge7 : q11EdgeS001G025082F01AtanP6 = N3.frac (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_3a4516dc05fbcdef
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (16189975717 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16189975717 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082F01AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (16189975717 : Int) * (8735264209589162366901815664006220624548352605418278460106803684311284375749618629464759101830947452551823162420312061917 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (141423715434827737266510640123470942848382402774075610897073304875485827912467829283045270565897769495917026683662999229998430469489 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanH0) = N3.frac (141423715434827737266510640123470942848382402774075610897073304875485827912467829283045270565897769495917026683662999229998430469489) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (16189975717 : Int) * (324305540551198627100884932802934559423082607669686585281768503886431845546120565000356668459507830292867827363784872106961 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) = N3.frac (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) / (13 : Rat)) = N3.frac (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((141423715434827737266510640123470942848382402774075610897073304875485827912467829283045270565897769495917026683662999229998430469489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanH0) - ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) / (13 : Rat))) = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((141423715434827737266510640123470942848382402774075610897073304875485827912467829283045270565897769495917026683662999229998430469489 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (5250498826412464568007065171290687263399800947457263772712481680736751705167186550910094558698451570212887123310225204623649216666037 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (555655038558734415944565952447589080099564639990881003418316989383695305681607161769481636124116131546809896492363837501844340061396611628872635234498376413 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanH0) + ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) / (13 : Rat))) = N3.frac (555655038558734415944565952447589080099564639990881003418316989383695305681607161769481636124116131546809896492363837501844340061396611628872635234498376413) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((32379951435 : Int) * 549755813888 - (16189975717 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G025082F01AtanUp - q11EdgeS001G025082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((555655038558734415944565952447589080099564639990881003418316989383695305681607161769481636124116131546809896492363837501844340061396611628872635234498376413 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanH0) + ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F01AtanUp - q11EdgeS001G025082F01AtanDown)) = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082F01AtanSeries.lo = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfb586cbf7e29329
  have hBridge52 : q11EdgeS001G025082F01AtanSeries.hi = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3de393c771351c8d
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanH0) - ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) / (13 : Rat))) = q11EdgeS001G025082F01AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanH0) + ((q11EdgeS001G025082F01AtanDown * q11EdgeS001G025082F01AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F01AtanUp - q11EdgeS001G025082F01AtanDown)) = q11EdgeS001G025082F01AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_eb0b2ef31d8d2a6b : q11EdgeS001G025082F01AtanShifted.lo = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e55399d691b7aef6 : q11EdgeS001G025082F01AtanShifted.hi = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanShifted_exact : atanS q11EdgeS001G025082F01AtanReduced = q11EdgeS001G025082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082F01AtanReduced q11EdgeS001G025082F01AtanRatio q11EdgeS001G025082F01AtanIndex q11EdgeS001G025082F01AtanSeries q11EdgeS001G025082F01AtanShifted
    q11EdgeS001G025082F01AtanIndex_exact q11EdgeS001G025082F01AtanRatio_exact q11EdgeS001G025082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01AtanSeries.lo = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_cfb586cbf7e29329
  have hBridge5 : q11EdgeS001G025082F01AtanSeries.hi = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3de393c771351c8d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082F01AtanSeries.lo) = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082F01AtanSeries.hi) = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082F01AtanShifted.lo = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb0b2ef31d8d2a6b
  have hBridge17 : q11EdgeS001G025082F01AtanShifted.hi = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e55399d691b7aef6
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082F01AtanSeries.lo) = q11EdgeS001G025082F01AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082F01AtanSeries.hi) = q11EdgeS001G025082F01AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082F01AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e30cd93afc386b90 : q11EdgeS001G025082F01AtanPositive.lo = N3.frac (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4bc26a0003683c82 : q11EdgeS001G025082F01AtanPositive.hi = N3.frac (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F01AtanPositive_exact : atanP q11EdgeS001G025082F01AtanMagnitude = q11EdgeS001G025082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082F01AtanMagnitude q11EdgeS001G025082F01AtanReduced q11EdgeS001G025082F01AtanShifted q11EdgeS001G025082F01AtanPositive
    q11EdgeS001G025082F01AtanReduced_exact q11EdgeS001G025082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01AtanMagnitude = N3.frac (4887265530481688538829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (4887265530481688538829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4743338520956688538828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082F01AtanShifted.lo = N3.frac (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_eb0b2ef31d8d2a6b
  have hBridge24 : q11EdgeS001G025082F01AtanShifted.hi = N3.frac (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e55399d691b7aef6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (555655038575899841170271991273588109300740564825163913981835498354697591478277678123868396665903141851069539539348017691341869520420714908227315509354558173 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F01AtanShifted.hi) = N3.frac (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (555655038558734415908179995580550700643275678353836540682956368817816467736709663721975946807307528749002941200583568120269032296856750960830746163002740003 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F01AtanShifted.lo) = N3.frac (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082F01AtanPositive.lo = N3.frac (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e30cd93afc386b90
  have hBridge46 : q11EdgeS001G025082F01AtanPositive.hi = N3.frac (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bc26a0003683c82
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F01AtanShifted.hi) = q11EdgeS001G025082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F01AtanShifted.lo) = q11EdgeS001G025082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082F01AtanValue_exact : atanI q11EdgeS001G025082F01AtanArgument = q11EdgeS001G025082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082F01AtanArgument q11EdgeS001G025082F01AtanMagnitude q11EdgeS001G025082F01AtanPositive q11EdgeS001G025082F01AtanValue
    q11EdgeS001G025082F01AtanMagnitude_exact q11EdgeS001G025082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01AtanArgument = N3.frac (4887265530481688538829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (4887265530481688538829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887265530481688538829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F01AtanPositive.lo = N3.frac (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e30cd93afc386b90
  have hBridge10 : q11EdgeS001G025082F01AtanPositive.hi = N3.frac (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4bc26a0003683c82
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1694738230561 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 279549046458518672810249005429192126561334868838599938286587830893479804423963618358139960362337326169769998261077792831948167980481730120668738395270225742201263275114496 rfl
  have hInt13 : (554864928700514530738737637565500677405718487491754571535387532802319571797907646889021820380972913132703338579900816786837606931076743454224882366624308973897184319632471 : Int) * 1099511627776 < ((1694738230561 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 80436011970880034549966155443852804619325875702439742968966025737111862712385418079157161973649863182919676266573436168564994424570534357083174508204974257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G025082F01AtanPositive.lo) = N3.frac (1694738230561) 1099511627776 := root129_rdn_cert (1694738230561 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1694738230563 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 279549049200626282810214934477047428877422247802640863504040428295167664398872005234721378062910318897455163947466790140578380379341391297783219091752767210190240871350271 rfl
  have hInt17 : (554864928700841935244590526032334816340801898319452914120728075781633373180823600040619077458159243830905193575178402299699704084987200449664547050764740167997674841181097 : Int) * 1099511627776 ≤ (1694738230563 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 80436009228772424550000226395997502303238496738398817751513428335424002737477031202575744273076870455234510580184438859934782025710873179968693811722432789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G025082F01AtanPositive.hi) = N3.frac (1694738230563) 1099511627776 := root129_rup_cert (1694738230563 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082F01AtanValue.lo = N3.frac (1694738230561) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082F01AtanValue.hi = N3.frac (1694738230563) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1694738230561 : Int) * 1099511627776 = (1694738230561 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082F01AtanPositive.lo) = q11EdgeS001G025082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1694738230563 : Int) * 1099511627776 = (1694738230563 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082F01AtanPositive.hi) = q11EdgeS001G025082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082F01 : EV := ⟨⟨((1744332940849 : Rat) / 1099511627776), ((872166470427 : Rat) / 549755813888)⟩, ⟨((2993745727889 : Rat) / 2199023255552), ((2993745727891 : Rat) / 2199023255552)⟩, ⟨((1694738230561 : Rat) / 1099511627776), ((1694738230563 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082F01AtU_exact : edge q11EdgeS001G025082F01U q11EdgeS001G025082Y = q11EdgeS001G025082F01 := by
  refine q11Edge082_exact q11EdgeS001G025082F01U q11EdgeS001G025082Y q11EdgeS001G025082F01LogArgument q11EdgeS001G025082F01AtanArgument q11EdgeS001G025082F01LogValue q11EdgeS001G025082F01AtanValue q11EdgeS001G025082F01
    q11EdgeS001G025082F01LogArgument_exact q11EdgeS001G025082F01AtanArgument_exact q11EdgeS001G025082F01LogValue_exact q11EdgeS001G025082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F01U = N3.frac (4887265530481688538829) (1253160120374639605000) := rfl
  have hBridge5 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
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
  have hInt17 : 0 < (1253160120374639605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1253160120374639604999 rfl
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (4887265530481688538829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4887265530481688538829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082F01LogValue.lo = N3.frac (2993745727889) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082F01LogValue.hi = N3.frac (2993745727891) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2993745727889 : Int) * (2199023255552 : Int) = (2993745727889 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) = N3.frac (2993745727889) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2993745727891 : Int) * (2199023255552 : Int) = (2993745727891 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) = N3.frac (2993745727891) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082F01AtanValue.lo = N3.frac (1694738230561) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082F01AtanValue.hi = N3.frac (1694738230563) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2993745727889 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794722472337 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) - (1 : Rat)) = N3.frac (794722472337) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4887265530481688538829 : Int) * (794722472337 : Int) * (2755728247634176190085815336960000 : Int) = (3884019745351807350084579902873373 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) - (1 : Rat))) = N3.frac (3884019745351807350084579902873373) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1694738230561 : Int) * (4305825386928400297009086464 : Int) = (762245642038545915917265625 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.lo) = N3.frac (762245642038545915917265625) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((3884019745351807350084579902873373 : Int) * 4305825386928400297009086464 + (762245642038545915917265625 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (4371856956256476736271629902873373 : Int) * 2755728247634176190085815336960000 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.lo)) = N3.frac (4371856956256476736271629902873373) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2993745727891 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (794722472339 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) - (1 : Rat)) = N3.frac (794722472339) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (4887265530481688538829 : Int) * (794722472339 : Int) * (2755728247634176190085815336960000 : Int) = (3884019745361581881145543279951031 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) - (1 : Rat))) = N3.frac (3884019745361581881145543279951031) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1694738230563 : Int) * (4305825386928400297009086464 : Int) = (762245642039445459726796875 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.hi) = N3.frac (762245642039445459726796875) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3884019745361581881145543279951031 : Int) * 4305825386928400297009086464 + (762245642039445459726796875 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (4371856956266826975370693279951031 : Int) * 2755728247634176190085815336960000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.hi)) = N3.frac (4371856956266826975370693279951031) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (1744332940849 : Int) * 2755728247634176190085815336960000 ≤ (4371856956256476736271629902873373 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1003683268890951397554443358568448 rfl
  have hInt80 : (4371856956256476736271629902873373 : Int) * 1099511627776 < ((1744332940849 : Int)+1) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752044978743224792531371978391551 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.lo))) = N3.frac (1744332940849) 1099511627776 := root129_rdn_cert (1744332940849 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((1744332940854 : Int)-1) * 2755728247634176190085815336960000 < (4371856956266826975370693279951031 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1360978518036220084854615552557055 rfl
  have hInt84 : (4371856956266826975370693279951031 : Int) * 1099511627776 ≤ (1744332940854 : Int) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1394749729597956105231199784402944 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.hi))) = N3.frac (1744332940854) 1099511627776 := root129_rup_cert (1744332940854 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082F01.g.lo = N3.frac (1744332940849) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1744332940849 : Int) * 1099511627776 = (1744332940849 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.lo))) = q11EdgeS001G025082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082F01.g.hi = N3.frac (872166470427) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1744332940854 : Int) * 549755813888 = (872166470427 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F01AtanValue.hi))) = q11EdgeS001G025082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082F01.l.lo = N3.frac (2993745727889) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2993745727889 : Int) * 2199023255552 = (2993745727889 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.lo) = q11EdgeS001G025082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082F01.l.hi = N3.frac (2993745727891) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2993745727891 : Int) * 2199023255552 = (2993745727891 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F01LogValue.hi) = q11EdgeS001G025082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082F01.a.lo = N3.frac (1694738230561) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1694738230561 : Int) * 1099511627776 = (1694738230561 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082F01AtanValue.lo = q11EdgeS001G025082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082F01.a.hi = N3.frac (1694738230563) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1694738230563 : Int) * 1099511627776 = (1694738230563 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082F01AtanValue.hi = q11EdgeS001G025082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082F01_exact : edge (q11EdgeS001G025082X + frequencyEdge 1) q11EdgeS001G025082Y = q11EdgeS001G025082F01 := by
  rw [q11EdgeS001G025082F01U_exact]
  exact q11EdgeS001G025082F01AtU_exact

end Li2Lean.P0.Q11Data
end
