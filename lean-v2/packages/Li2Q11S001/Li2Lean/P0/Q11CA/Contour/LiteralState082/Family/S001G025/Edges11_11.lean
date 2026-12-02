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
def q11EdgeS001G025082F02U : Rat := ((6140425650856328143829 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082F02LogArgument : Rat := ((37725542157765170539827884517613620510781241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082F02AtanArgument : Rat := ((6140425650856328143829 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082F02U_exact : q11EdgeS001G025082X + frequencyEdge 2 = q11EdgeS001G025082F02U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : frequencyEdge 2 = N3.frac (5) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 2 + (5 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (6140425650856328143829 : Int) * 1253160120374639605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G025082X + frequencyEdge 2) = N3.frac (6140425650856328143829) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082F02U = N3.frac (6140425650856328143829) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (6140425650856328143829 : Int) * 1253160120374639605000 = (6140425650856328143829 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X + frequencyEdge 2) = q11EdgeS001G025082F02U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082F02LogArgument_exact : q11EdgeS001G025082F02U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082F02LogArgument := by
  have hBridge1 : q11EdgeS001G025082F02U = N3.frac (6140425650856328143829) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6140425650856328143829 : Int) * (6140425650856328143829 : Int) * (1570410287297381224857460033634556025000000 : Int) = (37704827173694361099102259517613620510781241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082F02U * q11EdgeS001G025082F02U) = N3.frac (37704827173694361099102259517613620510781241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02U ^ 2) = (q11EdgeS001G025082F02U * q11EdgeS001G025082F02U) := pow_two q11EdgeS001G025082F02U
  have hBridge8 : (q11EdgeS001G025082F02U ^ 2) = N3.frac (37704827173694361099102259517613620510781241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((37704827173694361099102259517613620510781241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (37725542157765170539827884517613620510781241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082F02U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (37725542157765170539827884517613620510781241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082F02LogArgument = N3.frac (37725542157765170539827884517613620510781241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (37725542157765170539827884517613620510781241 : Int) * 1570410287297381224857460033634556025000000 = (37725542157765170539827884517613620510781241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082F02U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082F02LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082F02AtanArgument_exact : q11EdgeS001G025082F02U / q11EdgeS001G025082Y = q11EdgeS001G025082F02AtanArgument := by
  have hBridge1 : q11EdgeS001G025082F02U = N3.frac (6140425650856328143829) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (6140425650856328143829 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (6140425650856328143829 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082F02U / q11EdgeS001G025082Y) = N3.frac (6140425650856328143829) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082F02AtanArgument = N3.frac (6140425650856328143829) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6140425650856328143829 : Int) * 143927009525000000000 = (6140425650856328143829 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082F02U / q11EdgeS001G025082Y) = q11EdgeS001G025082F02AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082F02LogK : Int := 5
def q11EdgeS001G025082F02LogDown : Rat := ((412707357057 : Rat) / 549755813888)
def q11EdgeS001G025082F02LogUp : Rat := ((825414714115 : Rat) / 1099511627776)
def q11EdgeS001G025082F02LogY : Rat := ((-137048456831 : Rat) / 962463170945)
theorem q11EdgeS001G025082F02LogK_exact : logRed q11EdgeS001G025082F02LogArgument = q11EdgeS001G025082F02LogK := by
  have hBridge1 : q11EdgeS001G025082F02LogArgument = N3.frac (37725542157765170539827884517613620510781241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-222780486030334760097893425521918448107639 : Int) * 37725542157765170539827884517613620510781241 + (5351795442023416364642684176752360126626638 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082F02LogArgument.num = (37725542157765170539827884517613620510781241 : Int) ∧ q11EdgeS001G025082F02LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (-222780486030334760097893425521918448107639) (5351795442023416364642684176752360126626638) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 37725542157765170539827884517613620510781241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (37725542157765170539827884517613620510781241 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 37725542157765170539827884517613620510781241 = 144 := N3.log2 hInt5 hInt6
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
  have hInt21 : (37725542157765170539827884517613620510781241 : Int) * 1 * (25126564596758099597719360538152896400000000 : Int) = (37725542157765170539827884517613620510781241 : Int) * 1570410287297381224857460033634556025000000 * (16 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082F02LogArgument / pow2z (4 : Int)) = N3.frac (37725542157765170539827884517613620510781241) (25126564596758099597719360538152896400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt40 : 0 < (25126564596758099597719360538152896400000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25126564596758099597719360538152896399999999 rfl
  have hInt41 : (4 : Int) * 25126564596758099597719360538152896400000000 < (37725542157765170539827884517613620510781241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12670368086263113228606211400229275932343722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082F02LogArgument / pow2z (4 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (144 : Int) - 140 = 4 := rfl
  have he : (Nat.log2 q11EdgeS001G025082F02LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082F02LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 37725542157765170539827884517613620510781241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082F02LogArgument (4) he hBridge42
theorem q11EdgeS001G025082F02LogDown_exact : rdn (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK) = q11EdgeS001G025082F02LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogArgument = N3.frac (37725542157765170539827884517613620510781241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50253129193516199195438721076305792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37725542157765170539827884517613620510781241 : Int) * 1 * (50253129193516199195438721076305792800000000 : Int) = (37725542157765170539827884517613620510781241 : Int) * 1570410287297381224857460033634556025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK) = N3.frac (37725542157765170539827884517613620510781241) (50253129193516199195438721076305792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50253129193516199195438721076305792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (825414714114 : Int) * 50253129193516199195438721076305792800000000 ≤ (37725542157765170539827884517613620510781241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16413117273469174831168087583703270155350016 rfl
  have hInt18 : (37725542157765170539827884517613620510781241 : Int) * 1099511627776 < ((825414714114 : Int)+1) * 50253129193516199195438721076305792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33840011920047024364270633492602522644649983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK)) = N3.frac (825414714114) 1099511627776 := root129_rdn_cert (825414714114 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F02LogDown = N3.frac (412707357057) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825414714114 : Int) * 549755813888 = (412707357057 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK)) = q11EdgeS001G025082F02LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F02LogUp_exact : rup (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK) = q11EdgeS001G025082F02LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F02LogK = pow2z (5 : Int) := by simp only [q11EdgeS001G025082F02LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F02LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogArgument = N3.frac (37725542157765170539827884517613620510781241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (50253129193516199195438721076305792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37725542157765170539827884517613620510781241 : Int) * 1 * (50253129193516199195438721076305792800000000 : Int) = (37725542157765170539827884517613620510781241 : Int) * 1570410287297381224857460033634556025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK) = N3.frac (37725542157765170539827884517613620510781241) (50253129193516199195438721076305792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (50253129193516199195438721076305792800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((825414714115 : Int)-1) * 50253129193516199195438721076305792800000000 < (37725542157765170539827884517613620510781241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16413117273469174831168087583703270155350015 rfl
  have hInt18 : (37725542157765170539827884517613620510781241 : Int) * 1099511627776 ≤ (825414714115 : Int) * 50253129193516199195438721076305792800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33840011920047024364270633492602522644649984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK)) = N3.frac (825414714115) 1099511627776 := root129_rup_cert (825414714115 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F02LogUp = N3.frac (825414714115) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (825414714115 : Int) * 1099511627776 = (825414714115 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082F02LogArgument / pow2z q11EdgeS001G025082F02LogK)) = q11EdgeS001G025082F02LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F02LogY_exact : logCoordinate q11EdgeS001G025082F02LogDown = q11EdgeS001G025082F02LogY := by
  have hBridge1 : q11EdgeS001G025082F02LogDown = N3.frac (412707357057) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((412707357057 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-137048456831 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082F02LogDown - (1 : Rat)) = N3.frac (-137048456831) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((412707357057 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (962463170945 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082F02LogDown + (1 : Rat)) = N3.frac (962463170945) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-137048456831 : Int) * 549755813888 * (962463170945 : Int) = (-137048456831 : Int) * 549755813888 * (962463170945 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082F02LogDown - (1 : Rat)) / (q11EdgeS001G025082F02LogDown + (1 : Rat))) = N3.frac (-137048456831) (962463170945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082F02LogDown = ((q11EdgeS001G025082F02LogDown - (1 : Rat)) / (q11EdgeS001G025082F02LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082F02LogDown = N3.frac (-137048456831) (962463170945) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt23 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-137048456831 : Int) * 962463170945 = (-137048456831 : Int) * 962463170945 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082F02LogDown = q11EdgeS001G025082F02LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082F02LogH0 : Rat := ((43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308 : Rat) / 42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375)
def q11EdgeS001G025082F02LogH1 : Rat := ((15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253 : Rat) / 46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375)
def q11EdgeS001G025082F02LogH2 : Rat := ((10162939302768235492835379004775276886041728561292130864262431996443321248 : Rat) / 50077803267271995488973802815826673318513537291886686568935957307824109375)
def q11EdgeS001G025082F02LogH3 : Rat := ((7846685976470421556705478788410474857473265429293 : Rat) / 54060123014811607951300238147763543345723094989375)
def q11EdgeS001G025082F02LogH4 : Rat := ((941702675032579404471484 : Rat) / 8337018198829538629737225)
def q11EdgeS001G025082F02LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F02LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F02LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F02LogP1 : Rat := ((18782279519758470562561 : Rat) / 926335355425504292193025)
def q11EdgeS001G025082F02LogP2 : Rat := ((352774023958338483587483034570589599814878721 : Rat) / 858097190711295364306352986472437195963858650625)
def q11EdgeS001G025082F02LogP3 : Rat := ((6625900325295484921963288926648607923046201297744262123974858164481 : Rat) / 794885766147174531571012743108359893944659322093439469348189798536890625)
def q11EdgeS001G025082F02LogP4 : Rat := ((124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841 : Rat) / 736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625)
def q11EdgeS001G025082F02LogP5 : Rat := ((2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801 : Rat) / 682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625)
def q11EdgeS001G025082F02LogP6 : Rat := ((43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361 : Rat) / 631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625)
theorem q11EdgeS001G025082F02LogH6_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 6 0 = q11EdgeS001G025082F02LogH6 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082F02LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082F02LogH5_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 5 1 = q11EdgeS001G025082F02LogH5 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F02LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18782279519758470562561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 926335355425504292193025 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH6)) = q11EdgeS001G025082F02LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 5 0 q11EdgeS001G025082F02LogH6 q11EdgeS001G025082F02LogH5 q11EdgeS001G025082F02LogH6_exact hBridge32
theorem q11EdgeS001G025082F02LogH4_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 4 2 = q11EdgeS001G025082F02LogH4 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH4 = N3.frac (941702675032579404471484) (8337018198829538629737225) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F02LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18782279519758470562561 : Int) * (1 : Int) * (926335355425504292193025 : Int) = (1707479956341679142051 : Int) * 926335355425504292193025 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH5) = N3.frac (1707479956341679142051) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8337018198829538629737225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 926335355425504292193025 + (1707479956341679142051 : Int) * 9) * (8337018198829538629737225 : Int) = (941702675032579404471484 : Int) * 9 * 926335355425504292193025 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH5)) = N3.frac (941702675032579404471484) (8337018198829538629737225) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8337018198829538629737225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8337018198829538629737225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (941702675032579404471484 : Int) * 8337018198829538629737225 = (941702675032579404471484 : Int) * 8337018198829538629737225 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH5)) = q11EdgeS001G025082F02LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 4 1 q11EdgeS001G025082F02LogH5 q11EdgeS001G025082F02LogH4 q11EdgeS001G025082F02LogH5_exact hBridge32
theorem q11EdgeS001G025082F02LogH3_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 3 3 = q11EdgeS001G025082F02LogH3 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH3 = N3.frac (7846685976470421556705478788410474857473265429293) (54060123014811607951300238147763543345723094989375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F02LogH4 = N3.frac (941702675032579404471484) (8337018198829538629737225) := rfl
  have hInt19 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8337018198829538629737225 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7722874716401658278757176878251934763674727855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18782279519758470562561 : Int) * (941702675032579404471484 : Int) * (7722874716401658278757176878251934763674727855625 : Int) = (17687322866966182564043130022648584828362510524 : Int) * 926335355425504292193025 * 8337018198829538629737225 := rfl
  have hBridge23 : ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH4) = N3.frac (17687322866966182564043130022648584828362510524) (7722874716401658278757176878251934763674727855625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7722874716401658278757176878251934763674727855625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (54060123014811607951300238147763543345723094989375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7722874716401658278757176878251934763674727855625 + (17687322866966182564043130022648584828362510524 : Int) * 7) * (54060123014811607951300238147763543345723094989375 : Int) = (7846685976470421556705478788410474857473265429293 : Int) * 7 * 7722874716401658278757176878251934763674727855625 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH4)) = N3.frac (7846685976470421556705478788410474857473265429293) (54060123014811607951300238147763543345723094989375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (54060123014811607951300238147763543345723094989375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (54060123014811607951300238147763543345723094989375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7846685976470421556705478788410474857473265429293 : Int) * 54060123014811607951300238147763543345723094989375 = (7846685976470421556705478788410474857473265429293 : Int) * 54060123014811607951300238147763543345723094989375 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH4)) = q11EdgeS001G025082F02LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 3 2 q11EdgeS001G025082F02LogH4 q11EdgeS001G025082F02LogH3 q11EdgeS001G025082F02LogH4_exact hBridge32
theorem q11EdgeS001G025082F02LogH2_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 2 4 = q11EdgeS001G025082F02LogH2 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH2 = N3.frac (10162939302768235492835379004775276886041728561292130864262431996443321248) (50077803267271995488973802815826673318513537291886686568935957307824109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F02LogH3 = N3.frac (7846685976470421556705478788410474857473265429293) (54060123014811607951300238147763543345723094989375) := rfl
  have hInt19 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (54060123014811607951300238147763543345723094989375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18782279519758470562561 : Int) * (7846685976470421556705478788410474857473265429293 : Int) * (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) = (147378649313836395040618441609942222339021102914793550475240534878499373 : Int) * 926335355425504292193025 * 54060123014811607951300238147763543345723094989375 := rfl
  have hBridge23 : ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH3) = N3.frac (147378649313836395040618441609942222339021102914793550475240534878499373) (50077803267271995488973802815826673318513537291886686568935957307824109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 50077803267271995488973802815826673318513537291886686568935957307824109375 + (147378649313836395040618441609942222339021102914793550475240534878499373 : Int) * 5) * (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) = (10162939302768235492835379004775276886041728561292130864262431996443321248 : Int) * 5 * 50077803267271995488973802815826673318513537291886686568935957307824109375 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH3)) = N3.frac (10162939302768235492835379004775276886041728561292130864262431996443321248) (50077803267271995488973802815826673318513537291886686568935957307824109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10162939302768235492835379004775276886041728561292130864262431996443321248 : Int) * 50077803267271995488973802815826673318513537291886686568935957307824109375 = (10162939302768235492835379004775276886041728561292130864262431996443321248 : Int) * 50077803267271995488973802815826673318513537291886686568935957307824109375 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH3)) = q11EdgeS001G025082F02LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 2 3 q11EdgeS001G025082F02LogH3 q11EdgeS001G025082F02LogH2 q11EdgeS001G025082F02LogH3_exact hBridge32
theorem q11EdgeS001G025082F02LogH1_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 1 5 = q11EdgeS001G025082F02LogH1 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH1 = N3.frac (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253) (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F02LogH2 = N3.frac (10162939302768235492835379004775276886041728561292130864262431996443321248) (50077803267271995488973802815826673318513537291886686568935957307824109375) := rfl
  have hInt19 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (50077803267271995488973802815826673318513537291886686568935957307824109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18782279519758470562561 : Int) * (10162939302768235492835379004775276886041728561292130864262431996443321248 : Int) * (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) = (190883166726932259791094730998845463252971207901255135858108149193607231447328291930121804596128 : Int) * 926335355425504292193025 * 50077803267271995488973802815826673318513537291886686568935957307824109375 := rfl
  have hBridge23 : ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH2) = N3.frac (190883166726932259791094730998845463252971207901255135858108149193607231447328291930121804596128) (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 + (190883166726932259791094730998845463252971207901255135858108149193607231447328291930121804596128 : Int) * 3) * (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) = (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253 : Int) * 3 * 46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH2)) = N3.frac (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253) (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253 : Int) * 46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 = (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253 : Int) * 46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH2)) = q11EdgeS001G025082F02LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 1 4 q11EdgeS001G025082F02LogH2 q11EdgeS001G025082F02LogH1 q11EdgeS001G025082F02LogH2_exact hBridge32
theorem q11EdgeS001G025082F02LogH0_exact : hsum (q11EdgeS001G025082F02LogY ^ 2) 0 6 = q11EdgeS001G025082F02LogH0 := by
  have hBridge1 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt2 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge6 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge8 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F02LogH0 = N3.frac (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308) (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F02LogH1 = N3.frac (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253) (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375) := rfl
  have hInt19 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (18782279519758470562561 : Int) * (15653829729565893612010785199241168713229427525641231541763087960365447904122741626757683875299253 : Int) * (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) = (294014605535411761391021053077036233980580442667180386907226723287905342615948953061366302459750262397226929995133066933 : Int) * 926335355425504292193025 * 46388839688516884056659071404726969749929368953219929217714939433515522018026240004482686212109375 := rfl
  have hBridge23 : ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH1) = N3.frac (294014605535411761391021053077036233980580442667180386907226723287905342615948953061366302459750262397226929995133066933) (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 + (294014605535411761391021053077036233980580442667180386907226723287905342615948953061366302459750262397226929995133066933 : Int) * 1) * (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) = (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308 : Int) * 1 * 42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH1)) = N3.frac (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308) (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308 : Int) * 42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 = (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308 : Int) * 42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F02LogY ^ 2) * q11EdgeS001G025082F02LogH1)) = q11EdgeS001G025082F02LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 0 5 q11EdgeS001G025082F02LogH1 q11EdgeS001G025082F02LogH0 q11EdgeS001G025082F02LogH1_exact hBridge32
theorem q11EdgeS001G025082F02LogP0_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F02LogP0 := by
  have hBridge1 : q11EdgeS001G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F02LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082F02LogP1_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F02LogP1 := by
  have hBridge1 : q11EdgeS001G025082F02LogP1 = N3.frac (18782279519758470562561) (926335355425504292193025) := rfl
  have hBridge2 : q11EdgeS001G025082F02LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt4 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge8 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge10 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (18782279519758470562561 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 1 * 926335355425504292193025 := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogP0 * (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18782279519758470562561 : Int) * 926335355425504292193025 = (18782279519758470562561 : Int) * 926335355425504292193025 := rfl
  have hBridge19 : (q11EdgeS001G025082F02LogP0 * (q11EdgeS001G025082F02LogY ^ 2)) = q11EdgeS001G025082F02LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 0 q11EdgeS001G025082F02LogP0 q11EdgeS001G025082F02LogP1 q11EdgeS001G025082F02LogP0_exact hBridge19
theorem q11EdgeS001G025082F02LogP2_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F02LogP2 := by
  have hBridge1 : q11EdgeS001G025082F02LogP2 = N3.frac (352774023958338483587483034570589599814878721) (858097190711295364306352986472437195963858650625) := rfl
  have hBridge2 : q11EdgeS001G025082F02LogP1 = N3.frac (18782279519758470562561) (926335355425504292193025) := rfl
  have hBridge3 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt4 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge8 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge10 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge9.trans hBridge8
  have hInt11 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (858097190711295364306352986472437195963858650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (18782279519758470562561 : Int) * (18782279519758470562561 : Int) * (858097190711295364306352986472437195963858650625 : Int) = (352774023958338483587483034570589599814878721 : Int) * 926335355425504292193025 * 926335355425504292193025 := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogP1 * (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (352774023958338483587483034570589599814878721) (858097190711295364306352986472437195963858650625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (858097190711295364306352986472437195963858650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (858097190711295364306352986472437195963858650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (352774023958338483587483034570589599814878721 : Int) * 858097190711295364306352986472437195963858650625 = (352774023958338483587483034570589599814878721 : Int) * 858097190711295364306352986472437195963858650625 := rfl
  have hBridge19 : (q11EdgeS001G025082F02LogP1 * (q11EdgeS001G025082F02LogY ^ 2)) = q11EdgeS001G025082F02LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 1 q11EdgeS001G025082F02LogP1 q11EdgeS001G025082F02LogP2 q11EdgeS001G025082F02LogP1_exact hBridge19
theorem q11EdgeS001G025082F02LogP3_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F02LogP3 := by
  have hBridge1 : q11EdgeS001G025082F02LogP3 = N3.frac (6625900325295484921963288926648607923046201297744262123974858164481) (794885766147174531571012743108359893944659322093439469348189798536890625) := rfl
  have hBridge2 : q11EdgeS001G025082F02LogP2 = N3.frac (352774023958338483587483034570589599814878721) (858097190711295364306352986472437195963858650625) := rfl
  have hBridge3 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt4 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge8 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge10 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge9.trans hBridge8
  have hInt11 : (858097190711295364306352986472437195963858650625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (794885766147174531571012743108359893944659322093439469348189798536890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (352774023958338483587483034570589599814878721 : Int) * (18782279519758470562561 : Int) * (794885766147174531571012743108359893944659322093439469348189798536890625 : Int) = (6625900325295484921963288926648607923046201297744262123974858164481 : Int) * 858097190711295364306352986472437195963858650625 * 926335355425504292193025 := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogP2 * (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (6625900325295484921963288926648607923046201297744262123974858164481) (794885766147174531571012743108359893944659322093439469348189798536890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (794885766147174531571012743108359893944659322093439469348189798536890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (794885766147174531571012743108359893944659322093439469348189798536890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6625900325295484921963288926648607923046201297744262123974858164481 : Int) * 794885766147174531571012743108359893944659322093439469348189798536890625 = (6625900325295484921963288926648607923046201297744262123974858164481 : Int) * 794885766147174531571012743108359893944659322093439469348189798536890625 := rfl
  have hBridge19 : (q11EdgeS001G025082F02LogP2 * (q11EdgeS001G025082F02LogY ^ 2)) = q11EdgeS001G025082F02LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 2 q11EdgeS001G025082F02LogP2 q11EdgeS001G025082F02LogP3 q11EdgeS001G025082F02LogP2_exact hBridge19
theorem q11EdgeS001G025082F02LogP4_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F02LogP4 := by
  have hBridge1 : q11EdgeS001G025082F02LogP4 = N3.frac (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841) (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625) := rfl
  have hBridge2 : q11EdgeS001G025082F02LogP3 = N3.frac (6625900325295484921963288926648607923046201297744262123974858164481) (794885766147174531571012743108359893944659322093439469348189798536890625) := rfl
  have hBridge3 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt4 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge8 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge10 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge9.trans hBridge8
  have hInt11 : (794885766147174531571012743108359893944659322093439469348189798536890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6625900325295484921963288926648607923046201297744262123974858164481 : Int) * (18782279519758470562561 : Int) * (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 : Int) = (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841 : Int) * 794885766147174531571012743108359893944659322093439469348189798536890625 * 926335355425504292193025 := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogP3 * (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841) (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841 : Int) * 736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 = (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841 : Int) * 736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 := rfl
  have hBridge19 : (q11EdgeS001G025082F02LogP3 * (q11EdgeS001G025082F02LogY ^ 2)) = q11EdgeS001G025082F02LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 3 q11EdgeS001G025082F02LogP3 q11EdgeS001G025082F02LogP4 q11EdgeS001G025082F02LogP3_exact hBridge19
theorem q11EdgeS001G025082F02LogP5_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F02LogP5 := by
  have hBridge1 : q11EdgeS001G025082F02LogP5 = N3.frac (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801) (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625) := rfl
  have hBridge2 : q11EdgeS001G025082F02LogP4 = N3.frac (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841) (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625) := rfl
  have hBridge3 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt4 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge8 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge10 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge9.trans hBridge8
  have hInt11 : (736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (124449511979758374420164374224186430839676746241133649485994556127142474962073087938595841 : Int) * (18782279519758470562561 : Int) * (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 : Int) = (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801 : Int) * 736330788706617207248556688963920154760783634178094114566903800531992412984543492134645812890625 * 926335355425504292193025 := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogP4 * (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801) (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801 : Int) * 682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 = (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801 : Int) * 682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 := rfl
  have hBridge19 : (q11EdgeS001G025082F02LogP4 * (q11EdgeS001G025082F02LogY ^ 2)) = q11EdgeS001G025082F02LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 4 q11EdgeS001G025082F02LogP4 q11EdgeS001G025082F02LogP5 q11EdgeS001G025082F02LogP4_exact hBridge19
theorem q11EdgeS001G025082F02LogP6_exact : (q11EdgeS001G025082F02LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F02LogP6 := by
  have hBridge1 : q11EdgeS001G025082F02LogP6 = N3.frac (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361) (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625) := rfl
  have hBridge2 : q11EdgeS001G025082F02LogP5 = N3.frac (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801) (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625) := rfl
  have hBridge3 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hInt4 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge8 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge10 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge9.trans hBridge8
  have hInt11 : (682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2337445520101352149802316069695701259497679733636917121403423110176353346951452903796056026180465690347684908801 : Int) * (18782279519758470562561 : Int) * (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 : Int) = (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361 : Int) * 682089242867286152594241334684426727140595161727833302339580702432036285481094966433534457963602228400954872095712890625 * 926335355425504292193025 := rfl
  have hBridge15 : (q11EdgeS001G025082F02LogP5 * (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361) (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361 : Int) * 631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 = (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361 : Int) * 631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 := rfl
  have hBridge19 : (q11EdgeS001G025082F02LogP5 * (q11EdgeS001G025082F02LogY ^ 2)) = q11EdgeS001G025082F02LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02LogY ^ 2) 5 q11EdgeS001G025082F02LogP5 q11EdgeS001G025082F02LogP6 q11EdgeS001G025082F02LogP5_exact hBridge19
def q11EdgeS001G025082F02LogPositive : QI := ⟨((873836992931 : Rat) / 274877906944), ((1747673985885 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082F02LogPositive_exact : logPos q11EdgeS001G025082F02LogArgument q11EdgeS001G025082F02LogK = q11EdgeS001G025082F02LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082F02LogArgument q11EdgeS001G025082F02LogK q11EdgeS001G025082F02LogDown q11EdgeS001G025082F02LogUp q11EdgeS001G025082F02LogY q11EdgeS001G025082F02LogH0 q11EdgeS001G025082F02LogP6 q11EdgeS001G025082F02LogPositive
    q11EdgeS001G025082F02LogDown_exact q11EdgeS001G025082F02LogUp_exact q11EdgeS001G025082F02LogY_exact q11EdgeS001G025082F02LogH0_exact q11EdgeS001G025082F02LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02LogDown = N3.frac (412707357057) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082F02LogUp = N3.frac (825414714115) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F02LogY = N3.frac (-137048456831) (962463170945) := rfl
  have hBridge7 : q11EdgeS001G025082F02LogH0 = N3.frac (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308) (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375) := rfl
  have hBridge8 : q11EdgeS001G025082F02LogP6 = N3.frac (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361) (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (412707357057 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 412707357056 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082F02LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (962463170945 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 962463170944 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-137048456831 : Int) * 1 < (0 : Int) * 962463170945 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137048456830 rfl
  have hBridge16 : q11EdgeS001G025082F02LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082F02LogY) = N3.frac (137048456831) (962463170945) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-137048456831) (962463170945))
  have hInt18 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-137048456831 : Int) * (43265636906174439374828225138195920043838075631520678434300810976506191327924931838374037154166690651657383872025045176308 : Int) * (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) = (-5929488771801568052016772640892392557348270135740574761287107362781999717409346585860021700154003795551798232187620032396071721959948 : Int) * 962463170945 * 42971622300639027613437204085118883809857495188853498047393584253218285985308982885312670851706940389260156942029912109375 := rfl
  have hBridge22 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0) = N3.frac (-5929488771801568052016772640892392557348270135740574761287107362781999717409346585860021700154003795551798232187620032396071721959948) (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-5929488771801568052016772640892392557348270135740574761287107362781999717409346585860021700154003795551798232187620032396071721959948 : Int) * (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) = (-11858977543603136104033545281784785114696540271481149522574214725563999434818693171720043400308007591103596464375240064792143443919896 : Int) * 1 * 41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) = N3.frac (-11858977543603136104033545281784785114696540271481149522574214725563999434818693171720043400308007591103596464375240064792143443919896) (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (608125984232865400825366314941050702251997016473851791711044257254552548260359444051793896419197358147265151466531520980977869938734467704178091636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (137048456831 : Int) * (43902555120750812906025622813407475742928603307484645223481751582345189006759941969243524151804380160289690207905372947181264449999361 : Int) * (608125984232865400825366314941050702251997016473851791711044257254552548260359444051793896419197358147265151466531520980977869938734467704178091636962890625 : Int) = (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * 962463170945 * 631843381223380636548691638146046777253806825635732473259498407637069949433315294378808223104499247813828930495556709627316730821939043212890625 := rfl
  have hBridge32 : ((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) = N3.frac (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991) (608125984232865400825366314941050702251997016473851791711044257254552548260359444051793896419197358147265151466531520980977869938734467704178091636962890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (962463170945 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-137048456831 : Int) * (-137048456831 : Int) * (926335355425504292193025 : Int) = (18782279519758470562561 : Int) * 962463170945 * 962463170945 := rfl
  have hBridge37 : (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) = N3.frac (18782279519758470562561) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082F02LogY ^ 2) = (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogY) := pow_two q11EdgeS001G025082F02LogY
  have hBridge39 : (q11EdgeS001G025082F02LogY ^ 2) = N3.frac (18782279519758470562561) (926335355425504292193025) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 926335355425504292193025 - (18782279519758470562561 : Int) * 1) * (926335355425504292193025 : Int) = (907553075905745821630464 : Int) * 1 * 926335355425504292193025 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2)) = N3.frac (907553075905745821630464) (926335355425504292193025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (608125984232865400825366314941050702251997016473851791711044257254552548260359444051793896419197358147265151466531520980977869938734467704178091636962890625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (926335355425504292193025 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (595795684895598590891351405768409545737574353582748206233907548237897822945259667059417501659976072032477744473989847019476900370531214242820915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (907553075905745821630464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * 926335355425504292193025 * (595795684895598590891351405768409545737574353582748206233907548237897822945259667059417501659976072032477744473989847019476900370531214242820915200000000000 : Int) = (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * 608125984232865400825366314941050702251997016473851791711044257254552548260359444051793896419197358147265151466531520980977869938734467704178091636962890625 * (907553075905745821630464 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))) = N3.frac (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991) (595795684895598590891351405768409545737574353582748206233907548237897822945259667059417501659976072032477744473989847019476900370531214242820915200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (595795684895598590891351405768409545737574353582748206233907548237897822945259667059417501659976072032477744473989847019476900370531214242820915200000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * (297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 : Int) = (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * 1 * 595795684895598590891351405768409545737574353582748206233907548237897822945259667059417501659976072032477744473989847019476900370531214242820915200000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2)))) = N3.frac (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991) (297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge61 : (q11EdgeS001G025082F02LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS001G025082F02LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082F02LogK : Rat) = N3.frac (5) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082F02LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((825414714115 : Int) * 549755813888 - (412707357057 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G025082F02LogUp - q11EdgeS001G025082F02LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (825414714114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (412707357057 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (825414714114 : Int) = (1 : Int) * 1099511627776 * (412707357057 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082F02LogUp - q11EdgeS001G025082F02LogDown) / q11EdgeS001G025082F02LogDown) = N3.frac (1) (825414714114) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (1251170938280757040871837952113660046048906142523771233091205851299585428185045300824776753485949751268203263395378678740901490778115549909923921920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-11858977543603136104033545281784785114696540271481149522574214725563999434818693171720043400308007591103596464375240064792143443919896 : Int) * 297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 - (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * 41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375) * (1251170938280757040871837952113660046048906142523771233091205851299585428185045300824776753485949751268203263395378678740901490778115549909923921920000000000 : Int) = (-358755051585076868866568231268021553041987767030896935789427476723201241186328766569714031155544315581412615824748334378135625735786391697662728845479200687 : Int) * 41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 * 297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) = N3.frac (-358755051585076868866568231268021553041987767030896935789427476723201241186328766569714031155544315581412615824748334378135625735786391697662728845479200687) (1251170938280757040871837952113660046048906142523771233091205851299585428185045300824776753485949751268203263395378678740901490778115549909923921920000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082F02LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (1251170938280757040871837952113660046048906142523771233091205851299585428185045300824776753485949751268203263395378678740901490778115549909923921920000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-358755051585076868866568231268021553041987767030896935789427476723201241186328766569714031155544315581412615824748334378135625735786391697662728845479200687 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1251170938280757040871837952113660046048906142523771233091205851299585428185045300824776753485949751268203263395378678740901490778115549909923921920000000000) * (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 : Int) = (38842509665568003688541127096627773795255804931936325405970288460651641419232332484077270423814640680059221648454226259830525298776769825290476484901552851612526793 : Int) * 1251170938280757040871837952113660046048906142523771233091205851299585428185045300824776753485949751268203263395378678740901490778115549909923921920000000000 * 200000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogK : Rat) * L2.lo)) = N3.frac (38842509665568003688541127096627773795255804931936325405970288460651641419232332484077270423814640680059221648454226259830525298776769825290476484901552851612526793) (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-11858977543603136104033545281784785114696540271481149522574214725563999434818693171720043400308007591103596464375240064792143443919896 : Int) * 297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 + (6016777430236815774859610227923163207367430343900933220105689179249300577333475674151936249444868485154174468912482919284726764107732383986084991 : Int) * 41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375) * (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 : Int) = (-1793775257672679692262894893796004135637165980445052604503298188371567260403173208600564177463340255430378602747266344196353846068973434395788884099980433813 : Int) * 41358603860123914616650187134398628598934467268039019349749794992801491350678337353390768455720935712911423272974463753828716162109375 * 297897842447799295445675702884204772868787176791374103116953774118948911472629833529708750829988036016238872236994923509738450185265607121410457600000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) = N3.frac (-1793775257672679692262894893796004135637165980445052604503298188371567260403173208600564177463340255430378602747266344196353846068973434395788884099980433813) (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (825414714114 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-1793775257672679692262894893796004135637165980445052604503298188371567260403173208600564177463340255430378602747266344196353846068973434395788884099980433813 : Int) * 825414714114 + (1 : Int) * 6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000) * (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 : Int) = (-1793775257665100647954096960066467754589079705609439854109126026060779567378030298274326723539138930834085062779715495859191665697097947219173357699980433813 : Int) * 6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 * 825414714114 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogUp - q11EdgeS001G025082F02LogDown) / q11EdgeS001G025082F02LogDown)) = N3.frac (-1793775257665100647954096960066467754589079705609439854109126026060779567378030298274326723539138930834085062779715495859191665697097947219173357699980433813) (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082F02LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1793775257665100647954096960066467754589079705609439854109126026060779567378030298274326723539138930834085062779715495859191665697097947219173357699980433813 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000) * (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 : Int) = (38842509666076370283091954185945467030885990631834540886418011138617111964898140454500577197141220327702966639042458525090665034258641853098411687629811559365941047 : Int) * 6255854691403785204359189760568300230244530712618856165456029256497927140925226504123883767429748756341016316976893393704507453890577749549619609600000000000 * 100000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogUp - q11EdgeS001G025082F02LogDown) / q11EdgeS001G025082F02LogDown)) + ((q11EdgeS001G025082F02LogK : Rat) * L2.hi)) = N3.frac (38842509666076370283091954185945467030885990631834540886418011138617111964898140454500577197141220327702966639042458525090665034258641853098411687629811559365941047) (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (3495347971724 : Int) * 12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 ≤ (38842509665568003688541127096627773795255804931936325405970288460651641419232332484077270423814640680059221648454226259830525298776769825290476484901552851612526793 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 152880146066669683268852564111358869127038210962739362509138321168835305821970459384687917847443744193351009534881524494952723716875477771283786583920603843002368 rfl
  have hInt115 : (38842509665568003688541127096627773795255804931936325405970288460651641419232332484077270423814640680059221648454226259830525298776769825290476484901552851612526793 : Int) * 1099511627776 < ((3495347971724 : Int)+1) * 12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12065586048081348293995189936998602518069310837120964085647168820428678641297612556482272565413784295535196484560613385084163397163159189317817013416079396156997631 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogK : Rat) * L2.lo))) = N3.frac (3495347971724) 1099511627776 := root129_rdn_cert (3495347971724 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((3495347971770 : Int)-1) * 12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 < (38842509666076370283091954185945467030885990631834540886418011138617111964898140454500577197141220327702966639042458525090665034258641853098411687629811559365941047 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9276883290927565249199970719332896501536071471873547117519684536076170951805628854285312998378759502721771501777667242325904318940087300042035742586699041023721471 rfl
  have hInt119 : (38842509666076370283091954185945467030885990631834540886418011138617111964898140454500577197141220327702966639042458525090665034258641853098411687629811559365941047 : Int) * 1099511627776 ≤ (3495347971770 : Int) * 12218466194148017977264042501109961387196349048083703448156307141597513947119583015866960483261228039728547494095494909579116120880034667089100800000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2941582903220452728064071781777064885660277576210156330636622605521342995313954161581647484882468537006775992317827667253211801939947367047065057413300958976278528 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogUp - q11EdgeS001G025082F02LogDown) / q11EdgeS001G025082F02LogDown)) + ((q11EdgeS001G025082F02LogK : Rat) * L2.hi))) = N3.frac (3495347971770) 1099511627776 := root129_rup_cert (3495347971770 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082F02LogPositive.lo = N3.frac (873836992931) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G025082F02LogPositive.hi = N3.frac (1747673985885) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (3495347971724 : Int) * 274877906944 = (873836992931 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogK : Rat) * L2.lo))) = q11EdgeS001G025082F02LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (3495347971770 : Int) * 549755813888 = (1747673985885 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082F02LogY * q11EdgeS001G025082F02LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F02LogY) * q11EdgeS001G025082F02LogP6) / ((1 : Rat) - (q11EdgeS001G025082F02LogY ^ 2))))) + ((q11EdgeS001G025082F02LogUp - q11EdgeS001G025082F02LogDown) / q11EdgeS001G025082F02LogDown)) + ((q11EdgeS001G025082F02LogK : Rat) * L2.hi))) = q11EdgeS001G025082F02LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082F02LogValue : QI := ⟨((873836992931 : Rat) / 274877906944), ((1747673985885 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082F02LogValue_exact : logI q11EdgeS001G025082F02LogArgument = q11EdgeS001G025082F02LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082F02LogArgument q11EdgeS001G025082F02LogK q11EdgeS001G025082F02LogPositive q11EdgeS001G025082F02LogValue q11EdgeS001G025082F02LogK_exact q11EdgeS001G025082F02LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02LogArgument = N3.frac (37725542157765170539827884517613620510781241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (37725542157765170539827884517613620510781241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 37725542157765170539827884517613620510781240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082F02LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F02LogPositive.lo = N3.frac (873836992931) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G025082F02LogPositive.hi = N3.frac (1747673985885) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G025082F02LogValue.lo = N3.frac (873836992931) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G025082F02LogValue.hi = N3.frac (1747673985885) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (873836992931 : Int) * 274877906944 = (873836992931 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G025082F02LogPositive.lo = q11EdgeS001G025082F02LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1747673985885 : Int) * 549755813888 = (1747673985885 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G025082F02LogPositive.hi = q11EdgeS001G025082F02LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082F02AtanMagnitude : Rat := ((6140425650856328143829 : Rat) / 143927009525000000000)
def q11EdgeS001G025082F02AtanReduced : Rat := ((143927009525000000000 : Rat) / 6140425650856328143829)
def q11EdgeS001G025082F02AtanRatio : Rat := ((143927009525000000000 : Rat) / 6140425650856328143829)
def q11EdgeS001G025082F02AtanDown : Rat := ((25771734651 : Rat) / 1099511627776)
def q11EdgeS001G025082F02AtanUp : Rat := ((6442933663 : Rat) / 274877906944)
def q11EdgeS001G025082F02AtanIndex : Nat := 0
theorem q11EdgeS001G025082F02AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082F02AtanArgument = q11EdgeS001G025082F02AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082F02AtanArgument = N3.frac (6140425650856328143829) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (6140425650856328143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6140425650856328143829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082F02AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082F02AtanMagnitude = N3.frac (6140425650856328143829) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6140425650856328143829 : Int) * 143927009525000000000 = (6140425650856328143829 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082F02AtanArgument = q11EdgeS001G025082F02AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082F02AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082F02AtanMagnitude = q11EdgeS001G025082F02AtanReduced := by
  have hBridge1 : q11EdgeS001G025082F02AtanMagnitude = N3.frac (6140425650856328143829) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (6140425650856328143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5996498641331328143828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (6140425650856328143829 : Int) = (143927009525000000000 : Int) * 1 * (6140425650856328143829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082F02AtanMagnitude) = N3.frac (143927009525000000000) (6140425650856328143829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082F02AtanReduced = N3.frac (143927009525000000000) (6140425650856328143829) := rfl
  have hInt14 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 6140425650856328143829 = (143927009525000000000 : Int) * 6140425650856328143829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082F02AtanMagnitude) = q11EdgeS001G025082F02AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082F02AtanIndex_exact : atIdx q11EdgeS001G025082F02AtanReduced = q11EdgeS001G025082F02AtanIndex := by
  have hBridge1 : q11EdgeS001G025082F02AtanReduced = N3.frac (143927009525000000000) (6140425650856328143829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (6140425650856328143829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6140425650856328143828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 6140425650856328143829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4989009574656328143828 rfl
  have hBridge13 : q11EdgeS001G025082F02AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082F02AtanIndex]
theorem q11EdgeS001G025082F02AtanRatio_exact : (q11EdgeS001G025082F02AtanReduced - (q11EdgeS001G025082F02AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082F02AtanReduced * ((q11EdgeS001G025082F02AtanIndex : Rat) / 4)) = q11EdgeS001G025082F02AtanRatio := by
  have hBridge1 : q11EdgeS001G025082F02AtanReduced = N3.frac (143927009525000000000) (6140425650856328143829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082F02AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082F02AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082F02AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 6140425650856328143829) * (6140425650856328143829 : Int) = (143927009525000000000 : Int) * 6140425650856328143829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082F02AtanReduced - ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (6140425650856328143829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6140425650856328143829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082F02AtanReduced * ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082F02AtanReduced * ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (6140425650856328143829 : Int) = (143927009525000000000 : Int) * 6140425650856328143829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F02AtanReduced - ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F02AtanReduced * ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (6140425650856328143829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082F02AtanRatio = N3.frac (143927009525000000000) (6140425650856328143829) := rfl
  have hInt35 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (6140425650856328143829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 6140425650856328143829 = (143927009525000000000 : Int) * 6140425650856328143829 := rfl
  have hBridge38 : ((q11EdgeS001G025082F02AtanReduced - ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F02AtanReduced * ((q11EdgeS001G025082F02AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082F02AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082F02AtanDown_exact : rdn q11EdgeS001G025082F02AtanRatio = q11EdgeS001G025082F02AtanDown := by
  have hBridge1 : q11EdgeS001G025082F02AtanRatio = N3.frac (143927009525000000000) (6140425650856328143829) := rfl
  have hInt2 : 0 < (6140425650856328143829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (25771734651 : Int) * 6140425650856328143829 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5701346719455648881321 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((25771734651 : Int)+1) * 6140425650856328143829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 439078931400679262507 rfl
  have hBridge5 : (rdn q11EdgeS001G025082F02AtanRatio) = N3.frac (25771734651) 1099511627776 := root129_rdn_cert (25771734651 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25771734651 : Int) * 1099511627776 = (25771734651 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082F02AtanRatio) = q11EdgeS001G025082F02AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082F02AtanUp_exact : rup q11EdgeS001G025082F02AtanRatio = q11EdgeS001G025082F02AtanUp := by
  have hBridge1 : q11EdgeS001G025082F02AtanRatio = N3.frac (143927009525000000000) (6140425650856328143829) := rfl
  have hInt2 : 0 < (6140425650856328143829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((25771734652 : Int)-1) * 6140425650856328143829 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5701346719455648881320 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (25771734652 : Int) * 6140425650856328143829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 439078931400679262508 rfl
  have hBridge5 : (rup q11EdgeS001G025082F02AtanRatio) = N3.frac (25771734652) 1099511627776 := root129_rup_cert (25771734652 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F02AtanUp = N3.frac (6442933663) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (25771734652 : Int) * 274877906944 = (6442933663 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082F02AtanRatio) = q11EdgeS001G025082F02AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082F02AtanH0 : Rat := ((993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G025082F02AtanH1 : Rat := ((822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G025082F02AtanH2 : Rat := ((135993858097112219752937588958877130597604017120578158069459439902796308677 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G025082F02AtanH3 : Rat := ((16069651439744424563383979114096341781685435265815 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G025082F02AtanH4 : Rat := ((13292206374998626934941727 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082F02AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F02AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F02AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F02AtanP1 : Rat := ((664182306921554091801 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082F02AtanP2 : Rat := ((441138136827637480441509690327165935423601 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082F02AtanP3 : Rat := ((292996145389256441334650533807586328605086557181427233775995401 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082F02AtanP4 : Rat := ((194602855763759407496391882665296757021770218419925689892865741688979859643307807201 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082F02AtanP5 : Rat := ((129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082F02AtanP6 : Rat := ((85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082F02AtanH6_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 6 0 = q11EdgeS001G025082F02AtanH6 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082F02AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082F02AtanH5_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 5 1 = q11EdgeS001G025082F02AtanH5 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F02AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-664182306921554091801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH6)) = q11EdgeS001G025082F02AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F02AtanDown ^ 2) 5 0 q11EdgeS001G025082F02AtanH6 q11EdgeS001G025082F02AtanH5 q11EdgeS001G025082F02AtanH6_exact hBridge33
private theorem root158SharedFracBridge_75d691ad29dfb650 : q11EdgeS001G025082F02AtanH4 = N3.frac (13292206374998626934941727) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanH4_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 4 2 = q11EdgeS001G025082F02AtanH4 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH4 = N3.frac (13292206374998626934941727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75d691ad29dfb650
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F02AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664182306921554091801 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-664182306921554091801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH5) = N3.frac (-664182306921554091801) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-664182306921554091801 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13292206374998626934941727 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH5)) = N3.frac (13292206374998626934941727) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13292206374998626934941727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13292206374998626934941727 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH5)) = q11EdgeS001G025082F02AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F02AtanDown ^ 2) 4 1 q11EdgeS001G025082F02AtanH5 q11EdgeS001G025082F02AtanH4 q11EdgeS001G025082F02AtanH5_exact hBridge33
private theorem root158SharedFracBridge_807ef5d2f17ca4e8 : q11EdgeS001G025082F02AtanH3 = N3.frac (16069651439744424563383979114096341781685435265815) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanH3_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 3 3 = q11EdgeS001G025082F02AtanH3 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH3 = N3.frac (16069651439744424563383979114096341781685435265815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_807ef5d2f17ca4e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F02AtanH4 = N3.frac (13292206374998626934941727) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_75d691ad29dfb650
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-664182306921554091801 : Int) * (13292206374998626934941727 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-980938699358219550936292254681633504260386703 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH4) = N3.frac (-980938699358219550936292254681633504260386703) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-980938699358219550936292254681633504260386703 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16069651439744424563383979114096341781685435265815 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH4)) = N3.frac (16069651439744424563383979114096341781685435265815) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16069651439744424563383979114096341781685435265815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16069651439744424563383979114096341781685435265815 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH4)) = q11EdgeS001G025082F02AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F02AtanDown ^ 2) 3 2 q11EdgeS001G025082F02AtanH4 q11EdgeS001G025082F02AtanH3 q11EdgeS001G025082F02AtanH4_exact hBridge33
private theorem root158SharedFracBridge_4a904e5834c658b0 : q11EdgeS001G025082F02AtanH2 = N3.frac (135993858097112219752937588958877130597604017120578158069459439902796308677) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanH2_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 2 4 = q11EdgeS001G025082F02AtanH2 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH2 = N3.frac (135993858097112219752937588958877130597604017120578158069459439902796308677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a904e5834c658b0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F02AtanH3 = N3.frac (16069651439744424563383979114096341781685435265815) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_807ef5d2f17ca4e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-664182306921554091801 : Int) * (16069651439744424563383979114096341781685435265815 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-10673178164674724995263719665519024222448587768900341180847519347082815 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH3) = N3.frac (-10673178164674724995263719665519024222448587768900341180847519347082815) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-10673178164674724995263719665519024222448587768900341180847519347082815 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135993858097112219752937588958877130597604017120578158069459439902796308677 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH3)) = N3.frac (135993858097112219752937588958877130597604017120578158069459439902796308677) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135993858097112219752937588958877130597604017120578158069459439902796308677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135993858097112219752937588958877130597604017120578158069459439902796308677 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH3)) = q11EdgeS001G025082F02AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F02AtanDown ^ 2) 2 3 q11EdgeS001G025082F02AtanH3 q11EdgeS001G025082F02AtanH2 q11EdgeS001G025082F02AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a4088f5d4293f4a8 : q11EdgeS001G025082F02AtanH1 = N3.frac (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanH1_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 1 5 = q11EdgeS001G025082F02AtanH1 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH1 = N3.frac (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4088f5d4293f4a8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F02AtanH2 = N3.frac (135993858097112219752937588958877130597604017120578158069459439902796308677) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a904e5834c658b0
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-664182306921554091801 : Int) * (135993858097112219752937588958877130597604017120578158069459439902796308677 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-90324714398102462445483159843984684165812453390632919463989738535845781760005261125127990857277 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH2) = N3.frac (-90324714398102462445483159843984684165812453390632919463989738535845781760005261125127990857277) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-90324714398102462445483159843984684165812453390632919463989738535845781760005261125127990857277 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH2)) = N3.frac (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH2)) = q11EdgeS001G025082F02AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F02AtanDown ^ 2) 1 4 q11EdgeS001G025082F02AtanH2 q11EdgeS001G025082F02AtanH1 q11EdgeS001G025082F02AtanH2_exact hBridge33
private theorem root158SharedFracBridge_d7eadcfd9002bc97 : q11EdgeS001G025082F02AtanH0 = N3.frac (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanH0_exact : hsum (-q11EdgeS001G025082F02AtanDown ^ 2) 0 6 = q11EdgeS001G025082F02AtanH0 := by
  have hBridge1 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge8 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (-664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F02AtanH0 = N3.frac (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7eadcfd9002bc97
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F02AtanH1 = N3.frac (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a4088f5d4293f4a8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-664182306921554091801 : Int) * (822084034686356074334746907395745610069543803747139417671219049795947057080266595975465019498009929 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-182004556880454290052748756950044035129215406573219206614983155009443075892239759789346155228550221592083190348825164043 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH1) = N3.frac (-182004556880454290052748756950044035129215406573219206614983155009443075892239759789346155228550221592083190348825164043) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-182004556880454290052748756950044035129215406573219206614983155009443075892239759789346155228550221592083190348825164043 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH1)) = N3.frac (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F02AtanDown ^ 2)) * q11EdgeS001G025082F02AtanH1)) = q11EdgeS001G025082F02AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F02AtanDown ^ 2) 0 5 q11EdgeS001G025082F02AtanH1 q11EdgeS001G025082F02AtanH0 q11EdgeS001G025082F02AtanH1_exact hBridge33
theorem q11EdgeS001G025082F02AtanP0_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F02AtanP0 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F02AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_06ad793637279667 : q11EdgeS001G025082F02AtanP1 = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanP1_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F02AtanP1 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP1 = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06ad793637279667
  have hBridge2 : q11EdgeS001G025082F02AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge10 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (664182306921554091801 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02AtanP0 * (q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (664182306921554091801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (664182306921554091801 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F02AtanP0 * (q11EdgeS001G025082F02AtanDown ^ 2)) = q11EdgeS001G025082F02AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02AtanDown ^ 2) 0 q11EdgeS001G025082F02AtanP0 q11EdgeS001G025082F02AtanP1 q11EdgeS001G025082F02AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bb4514bd0524f01f : q11EdgeS001G025082F02AtanP2 = N3.frac (441138136827637480441509690327165935423601) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanP2_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F02AtanP2 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP2 = N3.frac (441138136827637480441509690327165935423601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb4514bd0524f01f
  have hBridge2 : q11EdgeS001G025082F02AtanP1 = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_06ad793637279667
  have hBridge3 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge10 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (664182306921554091801 : Int) * (664182306921554091801 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (441138136827637480441509690327165935423601 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02AtanP1 * (q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (441138136827637480441509690327165935423601) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (441138136827637480441509690327165935423601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (441138136827637480441509690327165935423601 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F02AtanP1 * (q11EdgeS001G025082F02AtanDown ^ 2)) = q11EdgeS001G025082F02AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02AtanDown ^ 2) 1 q11EdgeS001G025082F02AtanP1 q11EdgeS001G025082F02AtanP2 q11EdgeS001G025082F02AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9de723d35590f1bb : q11EdgeS001G025082F02AtanP3 = N3.frac (292996145389256441334650533807586328605086557181427233775995401) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanP3_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F02AtanP3 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP3 = N3.frac (292996145389256441334650533807586328605086557181427233775995401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9de723d35590f1bb
  have hBridge2 : q11EdgeS001G025082F02AtanP2 = N3.frac (441138136827637480441509690327165935423601) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bb4514bd0524f01f
  have hBridge3 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge10 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (441138136827637480441509690327165935423601 : Int) * (664182306921554091801 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (292996145389256441334650533807586328605086557181427233775995401 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02AtanP2 * (q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (292996145389256441334650533807586328605086557181427233775995401) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (292996145389256441334650533807586328605086557181427233775995401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (292996145389256441334650533807586328605086557181427233775995401 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F02AtanP2 * (q11EdgeS001G025082F02AtanDown ^ 2)) = q11EdgeS001G025082F02AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02AtanDown ^ 2) 2 q11EdgeS001G025082F02AtanP2 q11EdgeS001G025082F02AtanP3 q11EdgeS001G025082F02AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d25c3650a7505a35 : q11EdgeS001G025082F02AtanP4 = N3.frac (194602855763759407496391882665296757021770218419925689892865741688979859643307807201) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanP4_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F02AtanP4 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP4 = N3.frac (194602855763759407496391882665296757021770218419925689892865741688979859643307807201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d25c3650a7505a35
  have hBridge2 : q11EdgeS001G025082F02AtanP3 = N3.frac (292996145389256441334650533807586328605086557181427233775995401) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9de723d35590f1bb
  have hBridge3 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge10 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (292996145389256441334650533807586328605086557181427233775995401 : Int) * (664182306921554091801 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (194602855763759407496391882665296757021770218419925689892865741688979859643307807201 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02AtanP3 * (q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (194602855763759407496391882665296757021770218419925689892865741688979859643307807201) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (194602855763759407496391882665296757021770218419925689892865741688979859643307807201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (194602855763759407496391882665296757021770218419925689892865741688979859643307807201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F02AtanP3 * (q11EdgeS001G025082F02AtanDown ^ 2)) = q11EdgeS001G025082F02AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02AtanDown ^ 2) 3 q11EdgeS001G025082F02AtanP3 q11EdgeS001G025082F02AtanP4 q11EdgeS001G025082F02AtanP3_exact hBridge19
private theorem root158SharedFracBridge_b76c5ea541263dde : q11EdgeS001G025082F02AtanP5 = N3.frac (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanP5_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F02AtanP5 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP5 = N3.frac (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b76c5ea541263dde
  have hBridge2 : q11EdgeS001G025082F02AtanP4 = N3.frac (194602855763759407496391882665296757021770218419925689892865741688979859643307807201) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d25c3650a7505a35
  have hBridge3 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge10 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (194602855763759407496391882665296757021770218419925689892865741688979859643307807201 : Int) * (664182306921554091801 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02AtanP4 * (q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F02AtanP4 * (q11EdgeS001G025082F02AtanDown ^ 2)) = q11EdgeS001G025082F02AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02AtanDown ^ 2) 4 q11EdgeS001G025082F02AtanP4 q11EdgeS001G025082F02AtanP5 q11EdgeS001G025082F02AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6593c95965fe0fc9 : q11EdgeS001G025082F02AtanP6 = N3.frac (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanP6_exact : (q11EdgeS001G025082F02AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F02AtanP6 := by
  have hBridge1 : q11EdgeS001G025082F02AtanP6 = N3.frac (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6593c95965fe0fc9
  have hBridge2 : q11EdgeS001G025082F02AtanP5 = N3.frac (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b76c5ea541263dde
  have hBridge3 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (25771734651 : Int) * (25771734651 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (664182306921554091801 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F02AtanDown ^ 2) = (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanDown) := pow_two q11EdgeS001G025082F02AtanDown
  have hBridge10 : (q11EdgeS001G025082F02AtanDown ^ 2) = N3.frac (664182306921554091801) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129251773674696172505399546293125518867047144049617944282968481654515231536862615218332563578610362859001 : Int) * (664182306921554091801 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F02AtanP5 * (q11EdgeS001G025082F02AtanDown ^ 2)) = N3.frac (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F02AtanP5 * (q11EdgeS001G025082F02AtanDown ^ 2)) = q11EdgeS001G025082F02AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F02AtanDown ^ 2) 5 q11EdgeS001G025082F02AtanP5 q11EdgeS001G025082F02AtanP6 q11EdgeS001G025082F02AtanP5_exact hBridge19
def q11EdgeS001G025082F02AtanSeries : QI := ⟨((30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Rat) / (385 * 2 ^ 520)), ((30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS001G025082F02AtanShifted : QI := ⟨((30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Rat) / (385 * 2 ^ 520)), ((30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS001G025082F02AtanPositive : QI := ⟨((39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821 : Rat) / (7343292236328125 * 2 ^ 520)), ((39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547 : Rat) / (7343292236328125 * 2 ^ 520))⟩
def q11EdgeS001G025082F02AtanValue : QI := ⟨((212667726203 : Rat) / 137438953472), ((850670904813 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_b2ab6268d2a55ee5 : q11EdgeS001G025082F02AtanSeries.lo = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_071205c35f7c97cb : q11EdgeS001G025082F02AtanSeries.hi = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanSeries_exact : atser q11EdgeS001G025082F02AtanRatio = q11EdgeS001G025082F02AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082F02AtanRatio q11EdgeS001G025082F02AtanDown q11EdgeS001G025082F02AtanUp q11EdgeS001G025082F02AtanH0 q11EdgeS001G025082F02AtanP6 q11EdgeS001G025082F02AtanSeries
    q11EdgeS001G025082F02AtanDown_exact q11EdgeS001G025082F02AtanUp_exact q11EdgeS001G025082F02AtanH0_exact q11EdgeS001G025082F02AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02AtanDown = N3.frac (25771734651) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082F02AtanUp = N3.frac (6442933663) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082F02AtanH0 = N3.frac (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_d7eadcfd9002bc97
  have hBridge7 : q11EdgeS001G025082F02AtanP6 = N3.frac (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6593c95965fe0fc9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (25771734651 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25771734651 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082F02AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (25771734651 : Int) * (993984198506579352727476132464209527581807514832677833233188869113139891400591620172624114857624514881230638019158959785717 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (25616697011198473556167848002803334699304408967225519781855372941350610978619003979503047502474445641711676783361196965786678343779767 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanH0) = N3.frac (25616697011198473556167848002803334699304408967225519781855372941350610978619003979503047502474445641711676783361196965786678343779767) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (25771734651 : Int) * (85846741212962298606463099776146164721360623214807945954138008595338261057712049830777476372973230033458400450479728373150801 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2212419435193530241352794081053776456590243333172020957056393772952614899567121545404086574111687992348673748256662425287398356180105451 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) = N3.frac (2212419435193530241352794081053776456590243333172020957056393772952614899567121545404086574111687992348673748256662425287398356180105451) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2212419435193530241352794081053776456590243333172020957056393772952614899567121545404086574111687992348673748256662425287398356180105451 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (170186110399502326257907237004136650506941794859386227465876444073278069197470888108006659547052922488359519096666340406722950475392727 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) / (13 : Rat)) = N3.frac (170186110399502326257907237004136650506941794859386227465876444073278069197470888108006659547052922488359519096666340406722950475392727) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((25616697011198473556167848002803334699304408967225519781855372941350610978619003979503047502474445641711676783361196965786678343779767 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (170186110399502326257907237004136650506941794859386227465876444073278069197470888108006659547052922488359519096666340406722950475392727 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanH0) - ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) / (13 : Rat))) = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((25616697011198473556167848002803334699304408967225519781855372941350610978619003979503047502474445641711676783361196965786678343779767 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (170186110399502326257907237004136650506941794859386227465876444073278069197470888108006659547052922488359519096666340406722950475392727 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (30968686430082736158196662981228724378217945149167303213125385265775466756927509618268332106627774787057027535094377962835648009795383916313180931152504940887 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanH0) + ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) / (13 : Rat))) = N3.frac (30968686430082736158196662981228724378217945149167303213125385265775466756927509618268332106627774787057027535094377962835648009795383916313180931152504940887) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((6442933663 : Int) * 1099511627776 - (25771734651 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082F02AtanUp - q11EdgeS001G025082F02AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((30968686430082736158196662981228724378217945149167303213125385265775466756927509618268332106627774787057027535094377962835648009795383916313180931152504940887 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanH0) + ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F02AtanUp - q11EdgeS001G025082F02AtanDown)) = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082F02AtanSeries.lo = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2ab6268d2a55ee5
  have hBridge52 : q11EdgeS001G025082F02AtanSeries.hi = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_071205c35f7c97cb
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanH0) - ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) / (13 : Rat))) = q11EdgeS001G025082F02AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanH0) + ((q11EdgeS001G025082F02AtanDown * q11EdgeS001G025082F02AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F02AtanUp - q11EdgeS001G025082F02AtanDown)) = q11EdgeS001G025082F02AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b87e03b1ea3efa3b : q11EdgeS001G025082F02AtanShifted.lo = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b4bc76eb5290627b : q11EdgeS001G025082F02AtanShifted.hi = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanShifted_exact : atanS q11EdgeS001G025082F02AtanReduced = q11EdgeS001G025082F02AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082F02AtanReduced q11EdgeS001G025082F02AtanRatio q11EdgeS001G025082F02AtanIndex q11EdgeS001G025082F02AtanSeries q11EdgeS001G025082F02AtanShifted
    q11EdgeS001G025082F02AtanIndex_exact q11EdgeS001G025082F02AtanRatio_exact q11EdgeS001G025082F02AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02AtanSeries.lo = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b2ab6268d2a55ee5
  have hBridge5 : q11EdgeS001G025082F02AtanSeries.hi = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_071205c35f7c97cb
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082F02AtanSeries.lo) = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * 1) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * 1 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082F02AtanSeries.hi) = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082F02AtanShifted.lo = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b87e03b1ea3efa3b
  have hBridge17 : q11EdgeS001G025082F02AtanShifted.hi = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4bc76eb5290627b
  have hInt18 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082F02AtanSeries.lo) = q11EdgeS001G025082F02AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082F02AtanSeries.hi) = q11EdgeS001G025082F02AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082F02AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e0cf5c04e219f7a6 : q11EdgeS001G025082F02AtanPositive.lo = N3.frac (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3af8a47b54296f00 : q11EdgeS001G025082F02AtanPositive.hi = N3.frac (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082F02AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F02AtanPositive_exact : atanP q11EdgeS001G025082F02AtanMagnitude = q11EdgeS001G025082F02AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082F02AtanMagnitude q11EdgeS001G025082F02AtanReduced q11EdgeS001G025082F02AtanShifted q11EdgeS001G025082F02AtanPositive
    q11EdgeS001G025082F02AtanReduced_exact q11EdgeS001G025082F02AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02AtanMagnitude = N3.frac (6140425650856328143829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (6140425650856328143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5996498641331328143828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082F02AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082F02AtanShifted.lo = N3.frac (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b87e03b1ea3efa3b
  have hBridge24 : q11EdgeS001G025082F02AtanShifted.hi = N3.frac (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b4bc76eb5290627b
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (30968686431284609350068319990310639311688314176880513498051399158856242186383277737713941870374092636736471943990911331317389559610131386949706920995426658647 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821 : Int) * 100000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F02AtanShifted.hi) = N3.frac (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 520 : Nat) : Int) - (30968686430082736158065619676221107586999356576674117992235040083733739361778784756331907993345722203213862407243147212519611180090950834200004259286452541097 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) = (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547 : Int) * 200000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F02AtanShifted.lo) = N3.frac (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082F02AtanPositive.lo = N3.frac (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0cf5c04e219f7a6
  have hBridge46 : q11EdgeS001G025082F02AtanPositive.hi = N3.frac (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af8a47b54296f00
  have hInt47 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F02AtanShifted.hi) = q11EdgeS001G025082F02AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) = (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F02AtanShifted.lo) = q11EdgeS001G025082F02AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082F02AtanValue_exact : atanI q11EdgeS001G025082F02AtanArgument = q11EdgeS001G025082F02AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082F02AtanArgument q11EdgeS001G025082F02AtanMagnitude q11EdgeS001G025082F02AtanPositive q11EdgeS001G025082F02AtanValue
    q11EdgeS001G025082F02AtanMagnitude_exact q11EdgeS001G025082F02AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02AtanArgument = N3.frac (6140425650856328143829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (6140425650856328143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6140425650856328143829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082F02AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F02AtanPositive.lo = N3.frac (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e0cf5c04e219f7a6
  have hBridge10 : q11EdgeS001G025082F02AtanPositive.hi = N3.frac (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547) (((7343292236328125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3af8a47b54296f00
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1701341809624 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) ≤ (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9748404621140955537188742601007725134741490546860847878864822234374962182973206704620789840795039684398502265057173567610052884390494595703517691891127059146262809826820096 rfl
  have hInt13 : (39001409744223837729311455959818837699607268221654617789564438959781040569021263074556119984572940721467298389912191446007438483576433074896213619249460679672157977492266821 : Int) * 1099511627776 < ((1701341809624 : Int)+1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 15456703059659336861912818064564788337326653207670751000156521299965268049342787367980389870114422325663325202725038979160919991012822930807111970547068140853737190173179903 rfl
  have hBridge14 : (rdn q11EdgeS001G025082F02AtanPositive.lo) = N3.frac (1701341809624) 1099511627776 := root129_rdn_cert (1701341809624 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1701341809626 : Int)-1) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) < (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 9748404762455677700952526880948765791282015523653810914655581435787620236014761209479447649740107158432983370142510310005608924383436027785097345556570126716909856564969471 rfl
  have hInt17 : (39001409744246761641333284955751707488260814309288174851283154447290013390850995283968658879055526902796845760648969974754299485148726945414143317719742307083420537425551547 : Int) * 1099511627776 ≤ (1701341809626 : Int) * ((7343292236328125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 15456702918344614698149033784623747680786128230877787964365762098552609996301232863121732061169354851628844097639702236765363951019881498725532316881625073283090143435030528 rfl
  have hBridge18 : (rup q11EdgeS001G025082F02AtanPositive.hi) = N3.frac (1701341809626) 1099511627776 := root129_rup_cert (1701341809626 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082F02AtanValue.lo = N3.frac (212667726203) (137438953472) := rfl
  have hBridge20 : q11EdgeS001G025082F02AtanValue.hi = N3.frac (850670904813) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1701341809624 : Int) * 137438953472 = (212667726203 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082F02AtanPositive.lo) = q11EdgeS001G025082F02AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1701341809626 : Int) * 549755813888 = (850670904813 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082F02AtanPositive.hi) = q11EdgeS001G025082F02AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082F02 : EV := ⟨⟨((3371366307991 : Rat) / 1099511627776), ((3371366308105 : Rat) / 1099511627776)⟩, ⟨((873836992931 : Rat) / 549755813888), ((1747673985885 : Rat) / 1099511627776)⟩, ⟨((212667726203 : Rat) / 137438953472), ((850670904813 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G025082F02AtU_exact : edge q11EdgeS001G025082F02U q11EdgeS001G025082Y = q11EdgeS001G025082F02 := by
  refine q11Edge082_exact q11EdgeS001G025082F02U q11EdgeS001G025082Y q11EdgeS001G025082F02LogArgument q11EdgeS001G025082F02AtanArgument q11EdgeS001G025082F02LogValue q11EdgeS001G025082F02AtanValue q11EdgeS001G025082F02
    q11EdgeS001G025082F02LogArgument_exact q11EdgeS001G025082F02AtanArgument_exact q11EdgeS001G025082F02LogValue_exact q11EdgeS001G025082F02AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F02U = N3.frac (6140425650856328143829) (1253160120374639605000) := rfl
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
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (6140425650856328143829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6140425650856328143829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082F02U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082F02LogValue.lo = N3.frac (873836992931) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G025082F02LogValue.hi = N3.frac (1747673985885) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (873836992931 : Int) * (549755813888 : Int) = (873836992931 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) = N3.frac (873836992931) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1747673985885 : Int) * (1099511627776 : Int) = (1747673985885 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) = N3.frac (1747673985885) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082F02AtanValue.lo = N3.frac (212667726203) (137438953472) := rfl
  have hBridge37 : q11EdgeS001G025082F02AtanValue.hi = N3.frac (850670904813) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((873836992931 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (324081179043 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) - (1 : Rat)) = N3.frac (324081179043) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (6140425650856328143829 : Int) * (324081179043 : Int) * (688932061908544047521453834240000 : Int) = (1989996384755399487449806004575647 : Int) * 1253160120374639605000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) - (1 : Rat))) = N3.frac (1989996384755399487449806004575647) (688932061908544047521453834240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (538228173366050037126135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (212667726203 : Int) * (538228173366050037126135808 : Int) = (95651968296497728386171875 : Int) * 250632024074927921 * 137438953472 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.lo) = N3.frac (95651968296497728386171875) (538228173366050037126135808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (538228173366050037126135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1989996384755399487449806004575647 : Int) * 538228173366050037126135808 + (95651968296497728386171875 : Int) * 688932061908544047521453834240000) * (688932061908544047521453834240000 : Int) = (2112430904174916579784106004575647 : Int) * 688932061908544047521453834240000 * 538228173366050037126135808 := rfl
  have hBridge57 : ((q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.lo)) = N3.frac (2112430904174916579784106004575647) (688932061908544047521453834240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1747673985885 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (648162358109 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) - (1 : Rat)) = N3.frac (648162358109) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (6140425650856328143829 : Int) * (648162358109 : Int) * (1377864123817088095042907668480000 : Int) = (3979992769652028764869307556459361 : Int) * 1253160120374639605000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) - (1 : Rat))) = N3.frac (3979992769652028764869307556459361) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (850670904813 : Int) * (2152912693464200148504543232 : Int) = (382607873186440685449453125 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.hi) = N3.frac (382607873186440685449453125) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1377864123817088095042907668480000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((3979992769652028764869307556459361 : Int) * 2152912693464200148504543232 + (382607873186440685449453125 : Int) * 1377864123817088095042907668480000) * (1377864123817088095042907668480000 : Int) = (4224861808491350803556957556459361 : Int) * 1377864123817088095042907668480000 * 2152912693464200148504543232 := rfl
  have hBridge77 : ((q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.hi)) = N3.frac (4224861808491350803556957556459361) (1377864123817088095042907668480000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (688932061908544047521453834240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (3371366307991 : Int) * 688932061908544047521453834240000 ≤ (2112430904174916579784106004575647 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 454812276829500237445635686531072 rfl
  have hInt80 : (2112430904174916579784106004575647 : Int) * 1099511627776 < ((3371366307991 : Int)+1) * 688932061908544047521453834240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234119785079043810075818147708927 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.lo))) = N3.frac (3371366307991) 1099511627776 := root129_rdn_cert (3371366307991 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1377864123817088095042907668480000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((3371366308105 : Int)-1) * 1377864123817088095042907668480000 < (4224861808491350803556957556459361 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 811273663418123880007466940891135 rfl
  have hInt84 : (4224861808491350803556957556459361 : Int) * 1099511627776 ≤ (3371366308105 : Int) * 1377864123817088095042907668480000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 566590460398964215035440727588864 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.hi))) = N3.frac (3371366308105) 1099511627776 := root129_rup_cert (3371366308105 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082F02.g.lo = N3.frac (3371366307991) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (3371366307991 : Int) * 1099511627776 = (3371366307991 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.lo))) = q11EdgeS001G025082F02.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082F02.g.hi = N3.frac (3371366308105) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3371366308105 : Int) * 1099511627776 = (3371366308105 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082F02U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F02AtanValue.hi))) = q11EdgeS001G025082F02.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082F02.l.lo = N3.frac (873836992931) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (873836992931 : Int) * 549755813888 = (873836992931 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.lo) = q11EdgeS001G025082F02.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082F02.l.hi = N3.frac (1747673985885) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1747673985885 : Int) * 1099511627776 = (1747673985885 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F02LogValue.hi) = q11EdgeS001G025082F02.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082F02.a.lo = N3.frac (212667726203) (137438953472) := rfl
  have hInt107 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (212667726203 : Int) * 137438953472 = (212667726203 : Int) * 137438953472 := rfl
  have hBridge110 : q11EdgeS001G025082F02AtanValue.lo = q11EdgeS001G025082F02.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082F02.a.hi = N3.frac (850670904813) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (850670904813 : Int) * 549755813888 = (850670904813 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G025082F02AtanValue.hi = q11EdgeS001G025082F02.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082F02_exact : edge (q11EdgeS001G025082X + frequencyEdge 2) q11EdgeS001G025082Y = q11EdgeS001G025082F02 := by
  rw [q11EdgeS001G025082F02U_exact]
  exact q11EdgeS001G025082F02AtU_exact

end Li2Lean.P0.Q11Data
end
