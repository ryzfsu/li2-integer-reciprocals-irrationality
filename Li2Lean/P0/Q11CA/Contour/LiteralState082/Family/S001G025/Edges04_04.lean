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
def q11EdgeS001G025082P04U : Rat := ((2067655259638749427579 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082P04LogArgument : Rat := ((4295913256782593748367543807154500165801241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082P04AtanArgument : Rat := ((2067655259638749427579 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082P04U_exact : q11EdgeS001G025082X - pinnedEdge 4 = q11EdgeS001G025082P04U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (24 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (2067655259638749427579 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 4) = N3.frac (2067655259638749427579) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P04U = N3.frac (2067655259638749427579) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2067655259638749427579 : Int) * 1253160120374639605000 = (2067655259638749427579 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 4) = q11EdgeS001G025082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P04LogArgument_exact : q11EdgeS001G025082P04U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P04LogArgument := by
  have hBridge1 : q11EdgeS001G025082P04U = N3.frac (2067655259638749427579) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2067655259638749427579 : Int) * (2067655259638749427579 : Int) * (1570410287297381224857460033634556025000000 : Int) = (4275198272711784307641918807154500165801241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082P04U * q11EdgeS001G025082P04U) = N3.frac (4275198272711784307641918807154500165801241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04U ^ 2) = (q11EdgeS001G025082P04U * q11EdgeS001G025082P04U) := pow_two q11EdgeS001G025082P04U
  have hBridge8 : (q11EdgeS001G025082P04U ^ 2) = N3.frac (4275198272711784307641918807154500165801241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4275198272711784307641918807154500165801241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (4295913256782593748367543807154500165801241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P04U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (4295913256782593748367543807154500165801241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P04LogArgument = N3.frac (4295913256782593748367543807154500165801241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4295913256782593748367543807154500165801241 : Int) * 1570410287297381224857460033634556025000000 = (4295913256782593748367543807154500165801241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P04U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P04AtanArgument_exact : q11EdgeS001G025082P04U / q11EdgeS001G025082Y = q11EdgeS001G025082P04AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P04U = N3.frac (2067655259638749427579) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2067655259638749427579 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (2067655259638749427579 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P04U / q11EdgeS001G025082Y) = N3.frac (2067655259638749427579) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P04AtanArgument = N3.frac (2067655259638749427579) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2067655259638749427579 : Int) * 143927009525000000000 = (2067655259638749427579 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P04U / q11EdgeS001G025082Y) = q11EdgeS001G025082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P04LogK : Int := 2
def q11EdgeS001G025082P04LogDown : Rat := ((375969150861 : Rat) / 549755813888)
def q11EdgeS001G025082P04LogUp : Rat := ((751938301723 : Rat) / 1099511627776)
def q11EdgeS001G025082P04LogY : Rat := ((-173786663027 : Rat) / 925724964749)
theorem q11EdgeS001G025082P04LogK_exact : logRed q11EdgeS001G025082P04LogArgument = q11EdgeS001G025082P04LogK := by
  have hBridge1 : q11EdgeS001G025082P04LogArgument = N3.frac (4295913256782593748367543807154500165801241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-622746072738604738159048859005900414527639 : Int) * 4295913256782593748367543807154500165801241 + (1703544055414397246080801160232794899569319 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P04LogArgument.num = (4295913256782593748367543807154500165801241 : Int) ∧ q11EdgeS001G025082P04LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (-622746072738604738159048859005900414527639) (1703544055414397246080801160232794899569319) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4295913256782593748367543807154500165801241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4295913256782593748367543807154500165801241 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4295913256782593748367543807154500165801241 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3140820574594762449714920067269112050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4295913256782593748367543807154500165801241 : Int) * 1 * (3140820574594762449714920067269112050000000 : Int) = (4295913256782593748367543807154500165801241 : Int) * 1570410287297381224857460033634556025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P04LogArgument / pow2z (1 : Int)) = N3.frac (4295913256782593748367543807154500165801241) (3140820574594762449714920067269112050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3140820574594762449714920067269112050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140820574594762449714920067269112049999999 rfl
  have hInt41 : (4 : Int) * 3140820574594762449714920067269112050000000 < (4295913256782593748367543807154500165801241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 324457471968731446242951152387052297403722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082P04LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4295913256782593748367543807154500165801241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082P04LogArgument (1) he hBridge42
theorem q11EdgeS001G025082P04LogDown_exact : rdn (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK) = q11EdgeS001G025082P04LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogArgument = N3.frac (4295913256782593748367543807154500165801241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4295913256782593748367543807154500165801241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (4295913256782593748367543807154500165801241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK) = N3.frac (4295913256782593748367543807154500165801241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6281641149189524899429840134538224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (751938301722 : Int) * 6281641149189524899429840134538224100000000 ≤ (4295913256782593748367543807154500165801241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 923335221612597276804485575932478990870016 rfl
  have hInt18 : (4295913256782593748367543807154500165801241 : Int) * 1099511627776 < ((751938301722 : Int)+1) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5358305927576927622625354558605745109129983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK)) = N3.frac (751938301722) 1099511627776 := root129_rdn_cert (751938301722 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P04LogDown = N3.frac (375969150861) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751938301722 : Int) * 549755813888 = (375969150861 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK)) = q11EdgeS001G025082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P04LogUp_exact : rup (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK) = q11EdgeS001G025082P04LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P04LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G025082P04LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P04LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogArgument = N3.frac (4295913256782593748367543807154500165801241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6281641149189524899429840134538224100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4295913256782593748367543807154500165801241 : Int) * 1 * (6281641149189524899429840134538224100000000 : Int) = (4295913256782593748367543807154500165801241 : Int) * 1570410287297381224857460033634556025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK) = N3.frac (4295913256782593748367543807154500165801241) (6281641149189524899429840134538224100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6281641149189524899429840134538224100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((751938301723 : Int)-1) * 6281641149189524899429840134538224100000000 < (4295913256782593748367543807154500165801241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 923335221612597276804485575932478990870015 rfl
  have hInt18 : (4295913256782593748367543807154500165801241 : Int) * 1099511627776 ≤ (751938301723 : Int) * 6281641149189524899429840134538224100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5358305927576927622625354558605745109129984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK)) = N3.frac (751938301723) 1099511627776 := root129_rup_cert (751938301723 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P04LogUp = N3.frac (751938301723) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (751938301723 : Int) * 1099511627776 = (751938301723 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P04LogArgument / pow2z q11EdgeS001G025082P04LogK)) = q11EdgeS001G025082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P04LogY_exact : logCoordinate q11EdgeS001G025082P04LogDown = q11EdgeS001G025082P04LogY := by
  have hBridge1 : q11EdgeS001G025082P04LogDown = N3.frac (375969150861) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((375969150861 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-173786663027 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P04LogDown - (1 : Rat)) = N3.frac (-173786663027) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((375969150861 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (925724964749 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P04LogDown + (1 : Rat)) = N3.frac (925724964749) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-173786663027 : Int) * 549755813888 * (925724964749 : Int) = (-173786663027 : Int) * 549755813888 * (925724964749 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P04LogDown - (1 : Rat)) / (q11EdgeS001G025082P04LogDown + (1 : Rat))) = N3.frac (-173786663027) (925724964749) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P04LogDown = ((q11EdgeS001G025082P04LogDown - (1 : Rat)) / (q11EdgeS001G025082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P04LogDown = N3.frac (-173786663027) (925724964749) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt23 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-173786663027 : Int) * 925724964749 = (-173786663027 : Int) * 925724964749 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P04LogDown = q11EdgeS001G025082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P04LogH0 : Rat := ((1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748 : Rat) / 1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465)
def q11EdgeS001G025082P04LogH1 : Rat := ((636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427 : Rat) / 1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465)
def q11EdgeS001G025082P04LogH2 : Rat := ((447427873057106811275339182459900589769191994398405091049937688803406902368 : Rat) / 2180695834616264451411760621102120521885265724471647245039274640464075038465)
def q11EdgeS001G025082P04LogH3 : Rat := ((74755177153540949406216716913707122936618104722015 : Rat) / 508933616266461827624536080595990719237061066338693)
def q11EdgeS001G025082P04LogH4 : Rat := ((9698450052169450658187572 : Rat) / 84839704325594191970667099)
def q11EdgeS001G025082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P04LogP1 : Rat := ((30201804246060048802729 : Rat) / 856966710359537292633001)
def q11EdgeS001G025082P04LogP2 : Rat := ((912148979717330792886459463033377186357847441 : Rat) / 734391942664447081709287273587288195147274266001)
def q11EdgeS001G025082P04LogP3 : Rat := ((27548544928666222474527322625512807307452916653620285936985686466489 : Rat) / 629349447219701140378574493824565807181894869977387372305706966944899001)
def q11EdgeS001G025082P04LogP4 : Rat := ((832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481 : Rat) / 539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001)
def q11EdgeS001G025082P04LogP5 : Rat := ((25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649 : Rat) / 462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001)
def q11EdgeS001G025082P04LogP6 : Rat := ((758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121 : Rat) / 396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001)
theorem q11EdgeS001G025082P04LogH6_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 6 0 = q11EdgeS001G025082P04LogH6 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P04LogH5_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 5 1 = q11EdgeS001G025082P04LogH5 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30201804246060048802729 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 856966710359537292633001 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH6)) = q11EdgeS001G025082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 5 0 q11EdgeS001G025082P04LogH6 q11EdgeS001G025082P04LogH5 q11EdgeS001G025082P04LogH6_exact hBridge32
theorem q11EdgeS001G025082P04LogH4_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 4 2 = q11EdgeS001G025082P04LogH4 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH4 = N3.frac (9698450052169450658187572) (84839704325594191970667099) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9426633813954910218963011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30201804246060048802729 : Int) * (1 : Int) * (9426633813954910218963011 : Int) = (30201804246060048802729 : Int) * 856966710359537292633001 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH5) = N3.frac (30201804246060048802729) (9426633813954910218963011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9426633813954910218963011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (84839704325594191970667099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9426633813954910218963011 + (30201804246060048802729 : Int) * 9) * (84839704325594191970667099 : Int) = (9698450052169450658187572 : Int) * 9 * 9426633813954910218963011 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH5)) = N3.frac (9698450052169450658187572) (84839704325594191970667099) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (84839704325594191970667099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (84839704325594191970667099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9698450052169450658187572 : Int) * 84839704325594191970667099 = (9698450052169450658187572 : Int) * 84839704325594191970667099 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH5)) = q11EdgeS001G025082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 4 1 q11EdgeS001G025082P04LogH5 q11EdgeS001G025082P04LogH4 q11EdgeS001G025082P04LogH5_exact hBridge32
theorem q11EdgeS001G025082P04LogH3_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 3 3 = q11EdgeS001G025082P04LogH3 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH3 = N3.frac (74755177153540949406216716913707122936618104722015) (508933616266461827624536080595990719237061066338693) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P04LogH4 = N3.frac (9698450052169450658187572) (84839704325594191970667099) := rfl
  have hInt19 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (84839704325594191970667099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72704802323780261089219440085141531319580152334099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30201804246060048802729 : Int) * (9698450052169450658187572 : Int) * (72704802323780261089219440085141531319580152334099 : Int) = (292910689965812616713896689795084516719707483988 : Int) * 856966710359537292633001 * 84839704325594191970667099 := rfl
  have hBridge23 : ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH4) = N3.frac (292910689965812616713896689795084516719707483988) (72704802323780261089219440085141531319580152334099) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72704802323780261089219440085141531319580152334099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (508933616266461827624536080595990719237061066338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72704802323780261089219440085141531319580152334099 + (292910689965812616713896689795084516719707483988 : Int) * 7) * (508933616266461827624536080595990719237061066338693 : Int) = (74755177153540949406216716913707122936618104722015 : Int) * 7 * 72704802323780261089219440085141531319580152334099 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH4)) = N3.frac (74755177153540949406216716913707122936618104722015) (508933616266461827624536080595990719237061066338693) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (508933616266461827624536080595990719237061066338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (508933616266461827624536080595990719237061066338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (74755177153540949406216716913707122936618104722015 : Int) * 508933616266461827624536080595990719237061066338693 = (74755177153540949406216716913707122936618104722015 : Int) * 508933616266461827624536080595990719237061066338693 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH4)) = q11EdgeS001G025082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 3 2 q11EdgeS001G025082P04LogH4 q11EdgeS001G025082P04LogH3 q11EdgeS001G025082P04LogH4_exact hBridge32
theorem q11EdgeS001G025082P04LogH2_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 2 4 = q11EdgeS001G025082P04LogH2 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH2 = N3.frac (447427873057106811275339182459900589769191994398405091049937688803406902368) (2180695834616264451411760621102120521885265724471647245039274640464075038465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P04LogH3 = N3.frac (74755177153540949406216716913707122936618104722015) (508933616266461827624536080595990719237061066338693) := rfl
  have hInt19 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (508933616266461827624536080595990719237061066338693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (436139166923252890282352124220424104377053144894329449007854928092815007693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30201804246060048802729 : Int) * (74755177153540949406216716913707122936618104722015 : Int) * (436139166923252890282352124220424104377053144894329449007854928092815007693 : Int) = (2257741226770784198597411647895297078427769900815128408416552142118378935 : Int) * 856966710359537292633001 * 508933616266461827624536080595990719237061066338693 := rfl
  have hBridge23 : ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH3) = N3.frac (2257741226770784198597411647895297078427769900815128408416552142118378935) (436139166923252890282352124220424104377053144894329449007854928092815007693) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (436139166923252890282352124220424104377053144894329449007854928092815007693 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2180695834616264451411760621102120521885265724471647245039274640464075038465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 436139166923252890282352124220424104377053144894329449007854928092815007693 + (2257741226770784198597411647895297078427769900815128408416552142118378935 : Int) * 5) * (2180695834616264451411760621102120521885265724471647245039274640464075038465 : Int) = (447427873057106811275339182459900589769191994398405091049937688803406902368 : Int) * 5 * 436139166923252890282352124220424104377053144894329449007854928092815007693 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH3)) = N3.frac (447427873057106811275339182459900589769191994398405091049937688803406902368) (2180695834616264451411760621102120521885265724471647245039274640464075038465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2180695834616264451411760621102120521885265724471647245039274640464075038465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2180695834616264451411760621102120521885265724471647245039274640464075038465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (447427873057106811275339182459900589769191994398405091049937688803406902368 : Int) * 2180695834616264451411760621102120521885265724471647245039274640464075038465 = (447427873057106811275339182459900589769191994398405091049937688803406902368 : Int) * 2180695834616264451411760621102120521885265724471647245039274640464075038465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH3)) = q11EdgeS001G025082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 2 3 q11EdgeS001G025082P04LogH3 q11EdgeS001G025082P04LogH2 q11EdgeS001G025082P04LogH3_exact hBridge32
theorem q11EdgeS001G025082P04LogH1_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 1 5 = q11EdgeS001G025082P04LogH1 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH1 = N3.frac (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427) (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P04LogH2 = N3.frac (447427873057106811275339182459900589769191994398405091049937688803406902368) (2180695834616264451411760621102120521885265724471647245039274640464075038465) := rfl
  have hInt19 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2180695834616264451411760621102120521885265724471647245039274640464075038465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30201804246060048802729 : Int) * (447427873057106811275339182459900589769191994398405091049937688803406902368 : Int) * (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) = (13513129036301745001335721856969349432299185643878960060213380588082848234966267827671412994962272 : Int) * 856966710359537292633001 * 2180695834616264451411760621102120521885265724471647245039274640464075038465 := rfl
  have hBridge23 : ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH2) = N3.frac (13513129036301745001335721856969349432299185643878960060213380588082848234966267827671412994962272) (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 + (13513129036301745001335721856969349432299185643878960060213380588082848234966267827671412994962272 : Int) * 3) * (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) = (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427 : Int) * 3 * 1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH2)) = N3.frac (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427) (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427 : Int) * 1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 = (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427 : Int) * 1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH2)) = q11EdgeS001G025082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 1 4 q11EdgeS001G025082P04LogH2 q11EdgeS001G025082P04LogH1 q11EdgeS001G025082P04LogH2_exact hBridge32
theorem q11EdgeS001G025082P04LogH0_exact : hsum (q11EdgeS001G025082P04LogY ^ 2) 0 6 = q11EdgeS001G025082P04LogH0 := by
  have hBridge1 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt2 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge6 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge8 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P04LogH0 = N3.frac (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748) (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P04LogH1 = N3.frac (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427) (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465) := rfl
  have hInt19 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (30201804246060048802729 : Int) * (636441040931583656951430914789576283543929025040796491264453473768712739748402117645305379729423427 : Int) * (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) = (19221667732374380608535473699469326081414406830795794156122924922618332583703920255896796455334191581440805624764834132283 : Int) * 856966710359537292633001 * 1868783735685845735850285578797820802334889518190752593612720279541889674540307549452901900203383465 := rfl
  have hBridge23 : ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH1) = N3.frac (19221667732374380608535473699469326081414406830795794156122924922618332583703920255896796455334191581440805624764834132283) (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 + (19221667732374380608535473699469326081414406830795794156122924922618332583703920255896796455334191581440805624764834132283 : Int) * 1) * (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) = (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748 : Int) * 1 * 1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH1)) = N3.frac (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748) (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748 : Int) * 1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 = (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748 : Int) * 1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P04LogY ^ 2) * q11EdgeS001G025082P04LogH1)) = q11EdgeS001G025082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 0 5 q11EdgeS001G025082P04LogH1 q11EdgeS001G025082P04LogH0 q11EdgeS001G025082P04LogH1_exact hBridge32
theorem q11EdgeS001G025082P04LogP0_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P04LogP0 := by
  have hBridge1 : q11EdgeS001G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P04LogP1_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P04LogP1 := by
  have hBridge1 : q11EdgeS001G025082P04LogP1 = N3.frac (30201804246060048802729) (856966710359537292633001) := rfl
  have hBridge2 : q11EdgeS001G025082P04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt4 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge8 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge10 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (30201804246060048802729 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 1 * 856966710359537292633001 := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogP0 * (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30201804246060048802729 : Int) * 856966710359537292633001 = (30201804246060048802729 : Int) * 856966710359537292633001 := rfl
  have hBridge19 : (q11EdgeS001G025082P04LogP0 * (q11EdgeS001G025082P04LogY ^ 2)) = q11EdgeS001G025082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 0 q11EdgeS001G025082P04LogP0 q11EdgeS001G025082P04LogP1 q11EdgeS001G025082P04LogP0_exact hBridge19
theorem q11EdgeS001G025082P04LogP2_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P04LogP2 := by
  have hBridge1 : q11EdgeS001G025082P04LogP2 = N3.frac (912148979717330792886459463033377186357847441) (734391942664447081709287273587288195147274266001) := rfl
  have hBridge2 : q11EdgeS001G025082P04LogP1 = N3.frac (30201804246060048802729) (856966710359537292633001) := rfl
  have hBridge3 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt4 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge8 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge10 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge9.trans hBridge8
  have hInt11 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (734391942664447081709287273587288195147274266001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (30201804246060048802729 : Int) * (30201804246060048802729 : Int) * (734391942664447081709287273587288195147274266001 : Int) = (912148979717330792886459463033377186357847441 : Int) * 856966710359537292633001 * 856966710359537292633001 := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogP1 * (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (912148979717330792886459463033377186357847441) (734391942664447081709287273587288195147274266001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (734391942664447081709287273587288195147274266001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (734391942664447081709287273587288195147274266001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (912148979717330792886459463033377186357847441 : Int) * 734391942664447081709287273587288195147274266001 = (912148979717330792886459463033377186357847441 : Int) * 734391942664447081709287273587288195147274266001 := rfl
  have hBridge19 : (q11EdgeS001G025082P04LogP1 * (q11EdgeS001G025082P04LogY ^ 2)) = q11EdgeS001G025082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 1 q11EdgeS001G025082P04LogP1 q11EdgeS001G025082P04LogP2 q11EdgeS001G025082P04LogP1_exact hBridge19
theorem q11EdgeS001G025082P04LogP3_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P04LogP3 := by
  have hBridge1 : q11EdgeS001G025082P04LogP3 = N3.frac (27548544928666222474527322625512807307452916653620285936985686466489) (629349447219701140378574493824565807181894869977387372305706966944899001) := rfl
  have hBridge2 : q11EdgeS001G025082P04LogP2 = N3.frac (912148979717330792886459463033377186357847441) (734391942664447081709287273587288195147274266001) := rfl
  have hBridge3 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt4 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge8 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge10 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge9.trans hBridge8
  have hInt11 : (734391942664447081709287273587288195147274266001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (629349447219701140378574493824565807181894869977387372305706966944899001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (912148979717330792886459463033377186357847441 : Int) * (30201804246060048802729 : Int) * (629349447219701140378574493824565807181894869977387372305706966944899001 : Int) = (27548544928666222474527322625512807307452916653620285936985686466489 : Int) * 734391942664447081709287273587288195147274266001 * 856966710359537292633001 := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogP2 * (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (27548544928666222474527322625512807307452916653620285936985686466489) (629349447219701140378574493824565807181894869977387372305706966944899001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (629349447219701140378574493824565807181894869977387372305706966944899001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (629349447219701140378574493824565807181894869977387372305706966944899001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (27548544928666222474527322625512807307452916653620285936985686466489 : Int) * 629349447219701140378574493824565807181894869977387372305706966944899001 = (27548544928666222474527322625512807307452916653620285936985686466489 : Int) * 629349447219701140378574493824565807181894869977387372305706966944899001 := rfl
  have hBridge19 : (q11EdgeS001G025082P04LogP2 * (q11EdgeS001G025082P04LogY ^ 2)) = q11EdgeS001G025082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 2 q11EdgeS001G025082P04LogP2 q11EdgeS001G025082P04LogP3 q11EdgeS001G025082P04LogP2_exact hBridge19
theorem q11EdgeS001G025082P04LogP4_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P04LogP4 := by
  have hBridge1 : q11EdgeS001G025082P04LogP4 = N3.frac (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481) (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001) := rfl
  have hBridge2 : q11EdgeS001G025082P04LogP3 = N3.frac (27548544928666222474527322625512807307452916653620285936985686466489) (629349447219701140378574493824565807181894869977387372305706966944899001) := rfl
  have hBridge3 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt4 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge8 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge10 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge9.trans hBridge8
  have hInt11 : (629349447219701140378574493824565807181894869977387372305706966944899001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (27548544928666222474527322625512807307452916653620285936985686466489 : Int) * (30201804246060048802729 : Int) * (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 : Int) = (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481 : Int) * 629349447219701140378574493824565807181894869977387372305706966944899001 * 856966710359537292633001 := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogP3 * (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481) (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481 : Int) * 539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 = (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481 : Int) * 539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 := rfl
  have hBridge19 : (q11EdgeS001G025082P04LogP3 * (q11EdgeS001G025082P04LogY ^ 2)) = q11EdgeS001G025082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 3 q11EdgeS001G025082P04LogP3 q11EdgeS001G025082P04LogP4 q11EdgeS001G025082P04LogP3_exact hBridge19
theorem q11EdgeS001G025082P04LogP5_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P04LogP5 := by
  have hBridge1 : q11EdgeS001G025082P04LogP5 = N3.frac (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649) (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001) := rfl
  have hBridge2 : q11EdgeS001G025082P04LogP4 = N3.frac (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481) (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001) := rfl
  have hBridge3 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt4 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge8 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge10 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge9.trans hBridge8
  have hInt11 : (539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (832015761199367542187852390684683089089471282542861492926977317338734843323816843030248481 : Int) * (30201804246060048802729 : Int) * (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 : Int) = (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649 : Int) * 539331525450460529826922244963296046849895964845816044332675405351194711267044025816133304532001 * 856966710359537292633001 := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogP4 * (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649) (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649 : Int) * 462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 = (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649 : Int) * 462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 := rfl
  have hBridge19 : (q11EdgeS001G025082P04LogP4 * (q11EdgeS001G025082P04LogY ^ 2)) = q11EdgeS001G025082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 4 q11EdgeS001G025082P04LogP4 q11EdgeS001G025082P04LogP5 q11EdgeS001G025082P04LogP4_exact hBridge19
theorem q11EdgeS001G025082P04LogP6_exact : (q11EdgeS001G025082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P04LogP6 := by
  have hBridge1 : q11EdgeS001G025082P04LogP6 = N3.frac (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121) (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001) := rfl
  have hBridge2 : q11EdgeS001G025082P04LogP5 = N3.frac (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649) (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001) := rfl
  have hBridge3 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hInt4 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge8 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge10 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge9.trans hBridge8
  have hInt11 : (462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25128377149379942238475344056582316500495185627056675907348209422022633901096527602634464680175301275615420904649 : Int) * (30201804246060048802729 : Int) * (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 : Int) = (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121 : Int) * 462189163158472224722719479680533702514596916898922719411409881374618190517517369945193324219677780294795164783353165001 * 856966710359537292633001 := rfl
  have hBridge15 : (q11EdgeS001G025082P04LogP5 * (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121) (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121 : Int) * 396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 = (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121 : Int) * 396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 := rfl
  have hBridge19 : (q11EdgeS001G025082P04LogP5 * (q11EdgeS001G025082P04LogY ^ 2)) = q11EdgeS001G025082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04LogY ^ 2) 5 q11EdgeS001G025082P04LogP5 q11EdgeS001G025082P04LogP6 q11EdgeS001G025082P04LogP5_exact hBridge19
def q11EdgeS001G025082P04LogPositive : QI := ⟨((553234256351 : Rat) / 549755813888), ((138308564293 : Rat) / 137438953472)⟩
theorem q11EdgeS001G025082P04LogPositive_exact : logPos q11EdgeS001G025082P04LogArgument q11EdgeS001G025082P04LogK = q11EdgeS001G025082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P04LogArgument q11EdgeS001G025082P04LogK q11EdgeS001G025082P04LogDown q11EdgeS001G025082P04LogUp q11EdgeS001G025082P04LogY q11EdgeS001G025082P04LogH0 q11EdgeS001G025082P04LogP6 q11EdgeS001G025082P04LogPositive
    q11EdgeS001G025082P04LogDown_exact q11EdgeS001G025082P04LogUp_exact q11EdgeS001G025082P04LogY_exact q11EdgeS001G025082P04LogH0_exact q11EdgeS001G025082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04LogDown = N3.frac (375969150861) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082P04LogUp = N3.frac (751938301723) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P04LogY = N3.frac (-173786663027) (925724964749) := rfl
  have hBridge7 : q11EdgeS001G025082P04LogH0 = N3.frac (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748) (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465) := rfl
  have hBridge8 : q11EdgeS001G025082P04LogP6 = N3.frac (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121) (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (375969150861 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 375969150860 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (925724964749 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 925724964748 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-173786663027 : Int) * 1 < (0 : Int) * 925724964749 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 173786663026 rfl
  have hBridge16 : q11EdgeS001G025082P04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082P04LogY) = N3.frac (173786663027) (925724964749) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-173786663027) (925724964749))
  have hInt18 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-173786663027 : Int) * (1620707118076480639272758470792518605294492723885563016916658163885670362726901607115991664876517700302906051599083550860748 : Int) * (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) = (-281657281794617641271384418704379252490942025104803694131068772870147536281220910423651588766836093147742109818089007555455428477164196 : Int) * 925724964749 * 1601485450344106258664222997093049279213078317054767222760535238963052030143197686860094868421183508721465245974318716728465 := rfl
  have hBridge22 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0) = N3.frac (-281657281794617641271384418704379252490942025104803694131068772870147536281220910423651588766836093147742109818089007555455428477164196) (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-281657281794617641271384418704379252490942025104803694131068772870147536281220910423651588766836093147742109818089007555455428477164196 : Int) * (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) = (-563314563589235282542768837408758504981884050209607388262137545740295072562441820847303177533672186295484219636178015110910856954328392 : Int) * 1 * 1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) = N3.frac (-563314563589235282542768837408758504981884050209607388262137545740295072562441820847303177533672186295484219636178015110910856954328392) (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (366661816776689853596453483364118383621529922826450027806768365012357647292881649875245381223632096425410449017760713168258175731993894950425956721004666749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (173786663027 : Int) * (758922327686741444727562418210546291342155472511286563933728416419003230171335067656401709246452946360487400084542901807627570519987121 : Int) * (366661816776689853596453483364118383621529922826450027806768365012357647292881649875245381223632096425410449017760713168258175731993894950425956721004666749 : Int) = (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * 925724964749 * 396080726715743391453319047757236907409747112725102485597079137751485951195563385962408166339336593538431724152439894424280314437116054090798001 := rfl
  have hBridge32 : ((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) = N3.frac (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267) (366661816776689853596453483364118383621529922826450027806768365012357647292881649875245381223632096425410449017760713168258175731993894950425956721004666749) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (925724964749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-173786663027 : Int) * (-173786663027 : Int) * (856966710359537292633001 : Int) = (30201804246060048802729 : Int) * 925724964749 * 925724964749 := rfl
  have hBridge37 : (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) = N3.frac (30201804246060048802729) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082P04LogY ^ 2) = (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogY) := pow_two q11EdgeS001G025082P04LogY
  have hBridge39 : (q11EdgeS001G025082P04LogY ^ 2) = N3.frac (30201804246060048802729) (856966710359537292633001) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 856966710359537292633001 - (30201804246060048802729 : Int) * 1) * (856966710359537292633001 : Int) = (826764906113477243830272 : Int) * 1 * 856966710359537292633001 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2)) = N3.frac (826764906113477243830272) (856966710359537292633001) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (366661816776689853596453483364118383621529922826450027806768365012357647292881649875245381223632096425410449017760713168258175731993894950425956721004666749 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (856966710359537292633001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (353739671399364367880322557936318105522813473645887812368021996507938937620124740299091153422709785421975456947811985894900244113915235081723588047408201728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (826764906113477243830272 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * 856966710359537292633001 * (353739671399364367880322557936318105522813473645887812368021996507938937620124740299091153422709785421975456947811985894900244113915235081723588047408201728 : Int) = (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * 366661816776689853596453483364118383621529922826450027806768365012357647292881649875245381223632096425410449017760713168258175731993894950425956721004666749 * (826764906113477243830272 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))) = N3.frac (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267) (353739671399364367880322557936318105522813473645887812368021996507938937620124740299091153422709785421975456947811985894900244113915235081723588047408201728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (353739671399364367880322557936318105522813473645887812368021996507938937620124740299091153422709785421975456947811985894900244113915235081723588047408201728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * (176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 : Int) = (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * 1 * 353739671399364367880322557936318105522813473645887812368021996507938937620124740299091153422709785421975456947811985894900244113915235081723588047408201728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2)))) = N3.frac (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267) (176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS001G025082P04LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G025082P04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082P04LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082P04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((751938301723 : Int) * 549755813888 - (375969150861 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G025082P04LogUp - q11EdgeS001G025082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (751938301722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (375969150861 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (751938301722 : Int) = (1 : Int) * 1099511627776 * (375969150861 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082P04LogUp - q11EdgeS001G025082P04LogDown) / q11EdgeS001G025082P04LogDown) = N3.frac (1) (751938301722) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-563314563589235282542768837408758504981884050209607388262137545740295072562441820847303177533672186295484219636178015110910856954328392 : Int) * 176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 - (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * 1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285) * (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) = (-77621452198701704388112455510748778459005076762684627307848222741223140990176069630008021808749483517370514977509515481311251225869470573780773826270507380489 : Int) * 1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 * 176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) = N3.frac (-77621452198701704388112455510748778459005076762684627307848222741223140990176069630008021808749483517370514977509515481311251225869470573780773826270507380489) (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082P04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-77621452198701704388112455510748778459005076762684627307848222741223140990176069630008021808749483517370514977509515481311251225869470573780773826270507380489 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920) * (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 : Int) = (19605371508196184702171824151850724759826098894361883489345839096551217891421746683130921257690054640752764680442742267368164078818632205687396576457972685030217887098239303 : Int) * 204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogK : Rat) * L2.lo)) = N3.frac (19605371508196184702171824151850724759826098894361883489345839096551217891421746683130921257690054640752764680442742267368164078818632205687396576457972685030217887098239303) (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-563314563589235282542768837408758504981884050209607388262137545740295072562441820847303177533672186295484219636178015110910856954328392 : Int) * 176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 + (131890578825362207870544035792665456671063740661162919540583551863943648401010326877511330464160148284161329865971788587766921776271680965606875267 : Int) * 1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285) * (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) = (-77621451894034467301525755329792055777947871852527386380561878602475136184466241823674166721698310145160572441096843490916419588127881270593190795718625513719 : Int) * 1482535062065834156221848109811438173472446783515300632792397114557443631917764564090699662563995896896038548889204808202749178729880285 * 176869835699682183940161278968159052761406736822943906184010998253969468810062370149545576711354892710987728473905992947450122056957617540861794023704100864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) = N3.frac (-77621451894034467301525755329792055777947871852527386380561878602475136184466241823674166721698310145160572441096843490916419588127881270593190795718625513719) (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (751938301722 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-77621451894034467301525755329792055777947871852527386380561878602475136184466241823674166721698310145160572441096843490916419588127881270593190795718625513719 : Int) * 751938301722 + (1 : Int) * 204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920) * (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) = (-77621451893762789878304588912728265162382237988771007343023804655447874285182231758076288937625894101279160264702318755793883832237672832835934490990298714359 : Int) * 204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 * 751938301722 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogUp - q11EdgeS001G025082P04LogDown) / q11EdgeS001G025082P04LogDown)) = N3.frac (-77621451893762789878304588912728265162382237988771007343023804655447874285182231758076288937625894101279160264702318755793883832237672832835934490990298714359) (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082P04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-77621451893762789878304588912728265162382237988771007343023804655447874285182231758076288937625894101279160264702318755793883832237672832835934490990298714359 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920) * (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 : Int) = (19605371537277425786291281007480338554298279387557423667330388394631306232970561769295243380652513584228183247624370163455786630393961088348591293601201288645920587159537337 : Int) * 204284660233132922450886277208223705939424781030500211642532702983334736475622037522725141101614901081190826387361421854304890975786048259695372097378236497920 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogUp - q11EdgeS001G025082P04LogDown) / q11EdgeS001G025082P04LogDown)) + ((q11EdgeS001G025082P04LogK : Rat) * L2.hi)) = N3.frac (19605371537277425786291281007480338554298279387557423667330388394631306232970561769295243380652513584228183247624370163455786630393961088348591293601201288645920587159537337) (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1106468512702 : Int) * 19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 ≤ (19605371508196184702171824151850724759826098894361883489345839096551217891421746683130921257690054640752764680442742267368164078818632205687396576457972685030217887098239303 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6632879624234285729596734174468729426646256646048352313090898795018174116367474129606432548119554102610200708661243598824314479970779070021352207675032791336485265109680128 rfl
  have hInt115 : (19605371508196184702171824151850724759826098894361883489345839096551217891421746683130921257690054640752764680442742267368164078818632205687396576457972685030217887098239303 : Int) * 1099511627776 < ((1106468512702 : Int)+1) * 19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12849223745777322627917292201132438818614437956011985863877933505486008363073409270616836065849762483044136829806299226331410138539090339510753438208359208663514734890319871 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogK : Rat) * L2.lo))) = N3.frac (1106468512702) 1099511627776 := root129_rdn_cert (1106468512702 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1106468514344 : Int)-1) * 19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 < (19605371537277425786291281007480338554298279387557423667330388394631306232970561769295243380652513584228183247624370163455786630393961088348591293601201288645920587159537337 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11663971581655922015398744323282723775349287624433961616993257697872653706437327997283897304697680488647600752255521126756588362632584182879161810613515689812581607918272511 rfl
  have hInt119 : (19605371537277425786291281007480338554298279387557423667330388394631306232970561769295243380652513584228183247624370163455786630393961088348591293601201288645920587159537337 : Int) * 1099511627776 ≤ (1106468514344 : Int) * 19482103370011608357514026375601168245260694602060338176968832300504182479440883400223268613969316585654337538467542825155724618509869409532105645883392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7818131788355686342115282052318444469911406977626376559975574602631528773003555402939371309271636097006736786212021698399136255877285226652943835269876310187418392081727488 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogUp - q11EdgeS001G025082P04LogDown) / q11EdgeS001G025082P04LogDown)) + ((q11EdgeS001G025082P04LogK : Rat) * L2.hi))) = N3.frac (1106468514344) 1099511627776 := root129_rup_cert (1106468514344 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082P04LogPositive.lo = N3.frac (553234256351) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G025082P04LogPositive.hi = N3.frac (138308564293) (137438953472) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1106468512702 : Int) * 549755813888 = (553234256351 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogK : Rat) * L2.lo))) = q11EdgeS001G025082P04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1106468514344 : Int) * 137438953472 = (138308564293 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082P04LogY * q11EdgeS001G025082P04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P04LogY) * q11EdgeS001G025082P04LogP6) / ((1 : Rat) - (q11EdgeS001G025082P04LogY ^ 2))))) + ((q11EdgeS001G025082P04LogUp - q11EdgeS001G025082P04LogDown) / q11EdgeS001G025082P04LogDown)) + ((q11EdgeS001G025082P04LogK : Rat) * L2.hi))) = q11EdgeS001G025082P04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082P04LogValue : QI := ⟨((553234256351 : Rat) / 549755813888), ((138308564293 : Rat) / 137438953472)⟩
theorem q11EdgeS001G025082P04LogValue_exact : logI q11EdgeS001G025082P04LogArgument = q11EdgeS001G025082P04LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P04LogArgument q11EdgeS001G025082P04LogK q11EdgeS001G025082P04LogPositive q11EdgeS001G025082P04LogValue q11EdgeS001G025082P04LogK_exact q11EdgeS001G025082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04LogArgument = N3.frac (4295913256782593748367543807154500165801241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (4295913256782593748367543807154500165801241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4295913256782593748367543807154500165801240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P04LogPositive.lo = N3.frac (553234256351) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G025082P04LogPositive.hi = N3.frac (138308564293) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G025082P04LogValue.lo = N3.frac (553234256351) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G025082P04LogValue.hi = N3.frac (138308564293) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (553234256351 : Int) * 549755813888 = (553234256351 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G025082P04LogPositive.lo = q11EdgeS001G025082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (138308564293 : Int) * 137438953472 = (138308564293 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G025082P04LogPositive.hi = q11EdgeS001G025082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P04AtanMagnitude : Rat := ((2067655259638749427579 : Rat) / 143927009525000000000)
def q11EdgeS001G025082P04AtanReduced : Rat := ((143927009525000000000 : Rat) / 2067655259638749427579)
def q11EdgeS001G025082P04AtanRatio : Rat := ((143927009525000000000 : Rat) / 2067655259638749427579)
def q11EdgeS001G025082P04AtanDown : Rat := ((4783480581 : Rat) / 68719476736)
def q11EdgeS001G025082P04AtanUp : Rat := ((76535689297 : Rat) / 1099511627776)
def q11EdgeS001G025082P04AtanIndex : Nat := 0
theorem q11EdgeS001G025082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P04AtanArgument = q11EdgeS001G025082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P04AtanArgument = N3.frac (2067655259638749427579) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (2067655259638749427579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067655259638749427579 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P04AtanMagnitude = N3.frac (2067655259638749427579) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2067655259638749427579 : Int) * 143927009525000000000 = (2067655259638749427579 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082P04AtanArgument = q11EdgeS001G025082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P04AtanMagnitude = q11EdgeS001G025082P04AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P04AtanMagnitude = N3.frac (2067655259638749427579) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (2067655259638749427579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923728250113749427578 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (2067655259638749427579 : Int) = (143927009525000000000 : Int) * 1 * (2067655259638749427579 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P04AtanMagnitude) = N3.frac (143927009525000000000) (2067655259638749427579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P04AtanReduced = N3.frac (143927009525000000000) (2067655259638749427579) := rfl
  have hInt14 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 2067655259638749427579 = (143927009525000000000 : Int) * 2067655259638749427579 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P04AtanMagnitude) = q11EdgeS001G025082P04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P04AtanIndex_exact : atIdx q11EdgeS001G025082P04AtanReduced = q11EdgeS001G025082P04AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P04AtanReduced = N3.frac (143927009525000000000) (2067655259638749427579) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2067655259638749427579 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2067655259638749427578 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 2067655259638749427579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916239183438749427578 rfl
  have hBridge13 : q11EdgeS001G025082P04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P04AtanIndex]
theorem q11EdgeS001G025082P04AtanRatio_exact : (q11EdgeS001G025082P04AtanReduced - (q11EdgeS001G025082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P04AtanReduced * ((q11EdgeS001G025082P04AtanIndex : Rat) / 4)) = q11EdgeS001G025082P04AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P04AtanReduced = N3.frac (143927009525000000000) (2067655259638749427579) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 2067655259638749427579) * (2067655259638749427579 : Int) = (143927009525000000000 : Int) * 2067655259638749427579 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P04AtanReduced - ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (2067655259638749427579) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2067655259638749427579 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P04AtanReduced * ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P04AtanReduced * ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (2067655259638749427579 : Int) = (143927009525000000000 : Int) * 2067655259638749427579 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P04AtanReduced - ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P04AtanReduced * ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (2067655259638749427579) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P04AtanRatio = N3.frac (143927009525000000000) (2067655259638749427579) := rfl
  have hInt35 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2067655259638749427579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 2067655259638749427579 = (143927009525000000000 : Int) * 2067655259638749427579 := rfl
  have hBridge38 : ((q11EdgeS001G025082P04AtanReduced - ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P04AtanReduced * ((q11EdgeS001G025082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P04AtanDown_exact : rdn q11EdgeS001G025082P04AtanRatio = q11EdgeS001G025082P04AtanDown := by
  have hBridge1 : q11EdgeS001G025082P04AtanRatio = N3.frac (143927009525000000000) (2067655259638749427579) := rfl
  have hInt2 : 0 < (2067655259638749427579 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (76535689296 : Int) * 2067655259638749427579 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 813071175215802505616 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((76535689296 : Int)+1) * 2067655259638749427579 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254584084422946921962 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P04AtanRatio) = N3.frac (76535689296) 1099511627776 := root129_rdn_cert (76535689296 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76535689296 : Int) * 68719476736 = (4783480581 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P04AtanRatio) = q11EdgeS001G025082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P04AtanUp_exact : rup q11EdgeS001G025082P04AtanRatio = q11EdgeS001G025082P04AtanUp := by
  have hBridge1 : q11EdgeS001G025082P04AtanRatio = N3.frac (143927009525000000000) (2067655259638749427579) := rfl
  have hInt2 : 0 < (2067655259638749427579 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((76535689297 : Int)-1) * 2067655259638749427579 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 813071175215802505615 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (76535689297 : Int) * 2067655259638749427579 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1254584084422946921963 rfl
  have hBridge5 : (rup q11EdgeS001G025082P04AtanRatio) = N3.frac (76535689297) 1099511627776 := root129_rup_cert (76535689297 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P04AtanUp = N3.frac (76535689297) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (76535689297 : Int) * 1099511627776 = (76535689297 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P04AtanRatio) = q11EdgeS001G025082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P04AtanH0 : Rat := ((82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807 : Rat) / (35 * 2 ^ 360))
def q11EdgeS001G025082P04AtanH1 : Rat := ((17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419 : Rat) / (105 * 2 ^ 288))
def q11EdgeS001G025082P04AtanH2 : Rat := ((734644225528380458247019073498054866273712821030658343664308303727 : Rat) / (35 * 2 ^ 216))
def q11EdgeS001G025082P04AtanH3 : Rat := ((22217035051024328369197016677446485282020005 : Rat) / (7 * 2 ^ 144))
def q11EdgeS001G025082P04AtanH4 : Rat := ((4703645103031532770237 : Rat) / (9 * 2 ^ 72))
def q11EdgeS001G025082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P04AtanP1 : Rat := ((22881686468804097561 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G025082P04AtanP2 : Rat := ((523571575656652531585617581983606148721 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G025082P04AtanP3 : Rat := ((11980200638153267073155009683169631971382636453599159369481 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G025082P04AtanP4 : Rat := ((274127194835589825811230636731497087089294319607939794610917583603757969935841 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G025082P04AtanP5 : Rat := ((6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G025082P04AtanP6 : Rat := ((143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G025082P04AtanH6_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 6 0 = q11EdgeS001G025082P04AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P04AtanH5_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 5 1 = q11EdgeS001G025082P04AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-22881686468804097561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH6)) = q11EdgeS001G025082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P04AtanDown ^ 2) 5 0 q11EdgeS001G025082P04AtanH6 q11EdgeS001G025082P04AtanH5 q11EdgeS001G025082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9fb14806330e02c0 : q11EdgeS001G025082P04AtanH4 = N3.frac (4703645103031532770237) (((9 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanH4_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 4 2 = q11EdgeS001G025082P04AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH4 = N3.frac (4703645103031532770237) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9fb14806330e02c0
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-22881686468804097561 : Int) * (1 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (-2080153315345827051 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH5) = N3.frac (-2080153315345827051) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 72 : Nat) : Int) + (-2080153315345827051 : Int) * 9) * (((9 * 2 ^ 72 : Nat) : Int) : Int) = (4703645103031532770237 : Int) * 9 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH5)) = N3.frac (4703645103031532770237) (((9 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (4703645103031532770237 : Int) * ((9 * 2 ^ 72 : Nat) : Int) = (4703645103031532770237 : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH5)) = q11EdgeS001G025082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P04AtanDown ^ 2) 4 1 q11EdgeS001G025082P04AtanH5 q11EdgeS001G025082P04AtanH4 q11EdgeS001G025082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_dd27f008a590508d : q11EdgeS001G025082P04AtanH3 = N3.frac (22217035051024328369197016677446485282020005) (((7 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanH3_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 3 3 = q11EdgeS001G025082P04AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH3 = N3.frac (22217035051024328369197016677446485282020005) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dd27f008a590508d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P04AtanH4 = N3.frac (4703645103031532770237) (((9 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_9fb14806330e02c0
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-22881686468804097561 : Int) * (4703645103031532770237 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (-11958592500899253191243085028839460565773 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((9 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH4) = N3.frac (-11958592500899253191243085028839460565773) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 144 : Nat) : Int) + (-11958592500899253191243085028839460565773 : Int) * 7) * (((7 * 2 ^ 144 : Nat) : Int) : Int) = (22217035051024328369197016677446485282020005 : Int) * 7 * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH4)) = N3.frac (22217035051024328369197016677446485282020005) (((7 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt31 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt32 : (22217035051024328369197016677446485282020005 : Int) * ((7 * 2 ^ 144 : Nat) : Int) = (22217035051024328369197016677446485282020005 : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH4)) = q11EdgeS001G025082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P04AtanDown ^ 2) 3 2 q11EdgeS001G025082P04AtanH4 q11EdgeS001G025082P04AtanH3 q11EdgeS001G025082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_37a19673868e6478 : q11EdgeS001G025082P04AtanH2 = N3.frac (734644225528380458247019073498054866273712821030658343664308303727) (((35 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanH2_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 2 4 = q11EdgeS001G025082P04AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH2 = N3.frac (734644225528380458247019073498054866273712821030658343664308303727) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_37a19673868e6478
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P04AtanH3 = N3.frac (22217035051024328369197016677446485282020005) (((7 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_dd27f008a590508d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((7 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt22 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt23 : (-22881686468804097561 : Int) * (22217035051024328369197016677446485282020005 : Int) * (((7 * 2 ^ 216 : Nat) : Int) : Int) = (-508363230303969727681424057527631991710569354637087023173707805 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((7 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH3) = N3.frac (-508363230303969727681424057527631991710569354637087023173707805) (((7 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((7 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6)
  have hInt27 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((7 * 2 ^ 216 : Nat) : Int) + (-508363230303969727681424057527631991710569354637087023173707805 : Int) * 5) * (((35 * 2 ^ 216 : Nat) : Int) : Int) = (734644225528380458247019073498054866273712821030658343664308303727 : Int) * 5 * ((7 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH3)) = N3.frac (734644225528380458247019073498054866273712821030658343664308303727) (((35 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (734644225528380458247019073498054866273712821030658343664308303727 : Int) * ((35 * 2 ^ 216 : Nat) : Int) = (734644225528380458247019073498054866273712821030658343664308303727 : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH3)) = q11EdgeS001G025082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P04AtanDown ^ 2) 2 3 q11EdgeS001G025082P04AtanH3 q11EdgeS001G025082P04AtanH2 q11EdgeS001G025082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_54e1324193d0b982 : q11EdgeS001G025082P04AtanH1 = N3.frac (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419) (((105 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanH1_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 1 5 = q11EdgeS001G025082P04AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH1 = N3.frac (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_54e1324193d0b982
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P04AtanH2 = N3.frac (734644225528380458247019073498054866273712821030658343664308303727) (((35 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_37a19673868e6478
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((35 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt22 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-22881686468804097561 : Int) * (734644225528380458247019073498054866273712821030658343664308303727 : Int) * (((35 * 2 ^ 288 : Nat) : Int) : Int) = (-16809898834657808911376559998154829830457029897310194473160078728334899976014927909847 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((35 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH2) = N3.frac (-16809898834657808911376559998154829830457029897310194473160078728334899976014927909847) (((35 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 288 : Nat) : Int) + (-16809898834657808911376559998154829830457029897310194473160078728334899976014927909847 : Int) * 3) * (((105 * 2 ^ 288 : Nat) : Int) : Int) = (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419 : Int) * 3 * ((35 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH2)) = N3.frac (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419) (((105 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt31 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt32 : (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419 : Int) * ((105 * 2 ^ 288 : Nat) : Int) = (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419 : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH2)) = q11EdgeS001G025082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P04AtanDown ^ 2) 1 4 q11EdgeS001G025082P04AtanH2 q11EdgeS001G025082P04AtanH1 q11EdgeS001G025082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_6a7e5875db7ae052 : q11EdgeS001G025082P04AtanH0 = N3.frac (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807) (((35 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanH0_exact : hsum (-q11EdgeS001G025082P04AtanDown ^ 2) 0 6 = q11EdgeS001G025082P04AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge8 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (-22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P04AtanH0 = N3.frac (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6a7e5875db7ae052
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P04AtanH1 = N3.frac (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419) (((105 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_54e1324193d0b982
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((105 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 105 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 104)
  have hInt22 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt23 : (-22881686468804097561 : Int) * (17355883577838559048704249005144264914024594188215239526996758955075577695510623359927419 : Int) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (-132377295472389268309098302125976518568805640042060380745673036369633184534443078493574003229257784918308353 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((105 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH1) = N3.frac (-132377295472389268309098302125976518568805640042060380745673036369633184534443078493574003229257784918308353) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt27 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt28 : ((1 : Int) * ((35 * 2 ^ 360 : Nat) : Int) + (-132377295472389268309098302125976518568805640042060380745673036369633184534443078493574003229257784918308353 : Int) * 1) * (((35 * 2 ^ 360 : Nat) : Int) : Int) = (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807 : Int) * 1 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH1)) = N3.frac (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807) (((35 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt31 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt32 : (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807 : Int) * ((35 * 2 ^ 360 : Nat) : Int) = (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807 : Int) * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P04AtanDown ^ 2)) * q11EdgeS001G025082P04AtanH1)) = q11EdgeS001G025082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P04AtanDown ^ 2) 0 5 q11EdgeS001G025082P04AtanH1 q11EdgeS001G025082P04AtanH0 q11EdgeS001G025082P04AtanH1_exact hBridge33
theorem q11EdgeS001G025082P04AtanP0_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P04AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1a25a4368457eeee : q11EdgeS001G025082P04AtanP1 = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanP1_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P04AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP1 = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1a25a4368457eeee
  have hBridge2 : q11EdgeS001G025082P04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge10 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (22881686468804097561 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04AtanP0 * (q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22881686468804097561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (22881686468804097561 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P04AtanP0 * (q11EdgeS001G025082P04AtanDown ^ 2)) = q11EdgeS001G025082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04AtanDown ^ 2) 0 q11EdgeS001G025082P04AtanP0 q11EdgeS001G025082P04AtanP1 q11EdgeS001G025082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_101ca4d6fa40405f : q11EdgeS001G025082P04AtanP2 = N3.frac (523571575656652531585617581983606148721) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanP2_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P04AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP2 = N3.frac (523571575656652531585617581983606148721) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_101ca4d6fa40405f
  have hBridge2 : q11EdgeS001G025082P04AtanP1 = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_1a25a4368457eeee
  have hBridge3 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge10 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22881686468804097561 : Int) * (22881686468804097561 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (523571575656652531585617581983606148721 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04AtanP1 * (q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (523571575656652531585617581983606148721) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (523571575656652531585617581983606148721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (523571575656652531585617581983606148721 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P04AtanP1 * (q11EdgeS001G025082P04AtanDown ^ 2)) = q11EdgeS001G025082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04AtanDown ^ 2) 1 q11EdgeS001G025082P04AtanP1 q11EdgeS001G025082P04AtanP2 q11EdgeS001G025082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_aa57fd0662a9cb8e : q11EdgeS001G025082P04AtanP3 = N3.frac (11980200638153267073155009683169631971382636453599159369481) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanP3_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P04AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP3 = N3.frac (11980200638153267073155009683169631971382636453599159369481) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_aa57fd0662a9cb8e
  have hBridge2 : q11EdgeS001G025082P04AtanP2 = N3.frac (523571575656652531585617581983606148721) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_101ca4d6fa40405f
  have hBridge3 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge10 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (523571575656652531585617581983606148721 : Int) * (22881686468804097561 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (11980200638153267073155009683169631971382636453599159369481 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04AtanP2 * (q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (11980200638153267073155009683169631971382636453599159369481) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11980200638153267073155009683169631971382636453599159369481 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (11980200638153267073155009683169631971382636453599159369481 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P04AtanP2 * (q11EdgeS001G025082P04AtanDown ^ 2)) = q11EdgeS001G025082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04AtanDown ^ 2) 2 q11EdgeS001G025082P04AtanP2 q11EdgeS001G025082P04AtanP3 q11EdgeS001G025082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_952fe9ba30377583 : q11EdgeS001G025082P04AtanP4 = N3.frac (274127194835589825811230636731497087089294319607939794610917583603757969935841) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanP4_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P04AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP4 = N3.frac (274127194835589825811230636731497087089294319607939794610917583603757969935841) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_952fe9ba30377583
  have hBridge2 : q11EdgeS001G025082P04AtanP3 = N3.frac (11980200638153267073155009683169631971382636453599159369481) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_aa57fd0662a9cb8e
  have hBridge3 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge10 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11980200638153267073155009683169631971382636453599159369481 : Int) * (22881686468804097561 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (274127194835589825811230636731497087089294319607939794610917583603757969935841 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04AtanP3 * (q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (274127194835589825811230636731497087089294319607939794610917583603757969935841) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (274127194835589825811230636731497087089294319607939794610917583603757969935841 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (274127194835589825811230636731497087089294319607939794610917583603757969935841 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P04AtanP3 * (q11EdgeS001G025082P04AtanDown ^ 2)) = q11EdgeS001G025082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04AtanDown ^ 2) 3 q11EdgeS001G025082P04AtanP3 q11EdgeS001G025082P04AtanP4 q11EdgeS001G025082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_15f4ca41e3a81a4f : q11EdgeS001G025082P04AtanP5 = N3.frac (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanP5_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P04AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP5 = N3.frac (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_15f4ca41e3a81a4f
  have hBridge2 : q11EdgeS001G025082P04AtanP4 = N3.frac (274127194835589825811230636731497087089294319607939794610917583603757969935841) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_952fe9ba30377583
  have hBridge3 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge10 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (274127194835589825811230636731497087089294319607939794610917583603757969935841 : Int) * (22881686468804097561 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04AtanP4 * (q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P04AtanP4 * (q11EdgeS001G025082P04AtanDown ^ 2)) = q11EdgeS001G025082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04AtanDown ^ 2) 4 q11EdgeS001G025082P04AtanP4 q11EdgeS001G025082P04AtanP5 q11EdgeS001G025082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_738f76adee30fbf1 : q11EdgeS001G025082P04AtanP6 = N3.frac (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanP6_exact : (q11EdgeS001G025082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P04AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P04AtanP6 = N3.frac (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_738f76adee30fbf1
  have hBridge2 : q11EdgeS001G025082P04AtanP5 = N3.frac (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_15f4ca41e3a81a4f
  have hBridge3 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (4783480581 : Int) * (4783480581 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (22881686468804097561 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P04AtanDown ^ 2) = (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanDown) := pow_two q11EdgeS001G025082P04AtanDown
  have hBridge10 : (q11EdgeS001G025082P04AtanDown ^ 2) = N3.frac (22881686468804097561) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6272492524800740210834382757857346048436797160249369215315231062890847187575879211959309074583801 : Int) * (22881686468804097561 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P04AtanP5 * (q11EdgeS001G025082P04AtanDown ^ 2)) = N3.frac (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P04AtanP5 * (q11EdgeS001G025082P04AtanDown ^ 2)) = q11EdgeS001G025082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P04AtanDown ^ 2) 5 q11EdgeS001G025082P04AtanP5 q11EdgeS001G025082P04AtanP6 q11EdgeS001G025082P04AtanP5_exact hBridge19
def q11EdgeS001G025082P04AtanSeries : QI := ⟨((24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Rat) / (455 * 2 ^ 468)), ((24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Rat) / (455 * 2 ^ 468))⟩
def q11EdgeS001G025082P04AtanShifted : QI := ⟨((24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Rat) / (455 * 2 ^ 468)), ((24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Rat) / (455 * 2 ^ 468))⟩
def q11EdgeS001G025082P04AtanPositive : QI := ⟨((9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533 : Rat) / (8678436279296875 * 2 ^ 468)), ((9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131 : Rat) / (8678436279296875 * 2 ^ 468))⟩
def q11EdgeS001G025082P04AtanValue : QI := ⟨((825348196859 : Rat) / 549755813888), ((206337049215 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_c9fe7e2af28fc41e : q11EdgeS001G025082P04AtanSeries.lo = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_28a2217237762a84 : q11EdgeS001G025082P04AtanSeries.hi = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanSeries_exact : atser q11EdgeS001G025082P04AtanRatio = q11EdgeS001G025082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P04AtanRatio q11EdgeS001G025082P04AtanDown q11EdgeS001G025082P04AtanUp q11EdgeS001G025082P04AtanH0 q11EdgeS001G025082P04AtanP6 q11EdgeS001G025082P04AtanSeries
    q11EdgeS001G025082P04AtanDown_exact q11EdgeS001G025082P04AtanUp_exact q11EdgeS001G025082P04AtanH0_exact q11EdgeS001G025082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04AtanDown = N3.frac (4783480581) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G025082P04AtanUp = N3.frac (76535689297) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P04AtanH0 = N3.frac (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807) (((35 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_6a7e5875db7ae052
  have hBridge7 : q11EdgeS001G025082P04AtanP6 = N3.frac (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_738f76adee30fbf1
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (4783480581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4783480581 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((35 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt14 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt15 : (4783480581 : Int) * (82066613101611773707822722585500819439580083571749135094009510967257682694476852442735890940237646821199415807 : Int) * (((35 * 2 ^ 396 : Nat) : Int) : Int) = (392564050120000099332336361278293281948818632559819107925740105141183651992089779613829548824360615094343784641328943867 : Int) * 68719476736 * ((35 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanH0) = N3.frac (392564050120000099332336361278293281948818632559819107925740105141183651992089779613829548824360615094343784641328943867) (((35 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (4783480581 : Int) * (143525207330407947619215570154123508701443079678419835538822544903866216196832820920245300195300844531822869474209361 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) = N3.frac (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) / (13 : Rat)) = N3.frac (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : ((392564050120000099332336361278293281948818632559819107925740105141183651992089779613829548824360615094343784641328943867 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanH0) - ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) / (13 : Rat))) = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((35 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 35 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 34)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt37 : ((392564050120000099332336361278293281948818632559819107925740105141183651992089779613829548824360615094343784641328943867 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (686550042149005268244582862285092980948937498318557008065171315152644556999497472575443943240737097270874732661578158671918741 : Int) * ((35 * 2 ^ 396 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (24099807064661247953587192392196643319080139198707700478697959268797138942103403448271551290213522550445278643572226883856259469191967163987551 : Int) * ((35 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanH0) + ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) / (13 : Rat))) = N3.frac (24099807064661247953587192392196643319080139198707700478697959268797138942103403448271551290213522550445278643572226883856259469191967163987551) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((76535689297 : Int) * 68719476736 - (4783480581 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G025082P04AtanUp - q11EdgeS001G025082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt47 : ((24099807064661247953587192392196643319080139198707700478697959268797138942103403448271551290213522550445278643572226883856259469191967163987551 : Int) * 1099511627776 + (1 : Int) * ((455 * 2 ^ 468 : Nat) : Int)) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * ((455 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanH0) + ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P04AtanUp - q11EdgeS001G025082P04AtanDown)) = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P04AtanSeries.lo = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9fe7e2af28fc41e
  have hBridge52 : q11EdgeS001G025082P04AtanSeries.hi = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28a2217237762a84
  have hInt53 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt54 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt55 : (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanH0) - ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) / (13 : Rat))) = q11EdgeS001G025082P04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt58 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt59 : (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanH0) + ((q11EdgeS001G025082P04AtanDown * q11EdgeS001G025082P04AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P04AtanUp - q11EdgeS001G025082P04AtanDown)) = q11EdgeS001G025082P04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_a9e97bd44271dc3d : q11EdgeS001G025082P04AtanShifted.lo = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c9a4c9b86aa7fe0 : q11EdgeS001G025082P04AtanShifted.hi = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanShifted_exact : atanS q11EdgeS001G025082P04AtanReduced = q11EdgeS001G025082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P04AtanReduced q11EdgeS001G025082P04AtanRatio q11EdgeS001G025082P04AtanIndex q11EdgeS001G025082P04AtanSeries q11EdgeS001G025082P04AtanShifted
    q11EdgeS001G025082P04AtanIndex_exact q11EdgeS001G025082P04AtanRatio_exact q11EdgeS001G025082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04AtanSeries.lo = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c9fe7e2af28fc41e
  have hBridge5 : q11EdgeS001G025082P04AtanSeries.hi = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_28a2217237762a84
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt8 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt9 : ((0 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * 1) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * 1 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P04AtanSeries.lo) = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt13 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt14 : ((0 : Int) * ((455 * 2 ^ 468 : Nat) : Int) + (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * 1) * (((455 * 2 ^ 468 : Nat) : Int) : Int) = (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * 1 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P04AtanSeries.hi) = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P04AtanShifted.lo = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9e97bd44271dc3d
  have hBridge17 : q11EdgeS001G025082P04AtanShifted.hi = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c9a4c9b86aa7fe0
  have hInt18 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt19 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt20 : (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P04AtanSeries.lo) = q11EdgeS001G025082P04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt23 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt24 : (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * ((455 * 2 ^ 468 : Nat) : Int) = (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P04AtanSeries.hi) = q11EdgeS001G025082P04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a0a3d952b52f8b7a : q11EdgeS001G025082P04AtanPositive.lo = N3.frac (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_073ad48448270e34 : q11EdgeS001G025082P04AtanPositive.hi = N3.frac (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P04AtanPositive_exact : atanP q11EdgeS001G025082P04AtanMagnitude = q11EdgeS001G025082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P04AtanMagnitude q11EdgeS001G025082P04AtanReduced q11EdgeS001G025082P04AtanShifted q11EdgeS001G025082P04AtanPositive
    q11EdgeS001G025082P04AtanReduced_exact q11EdgeS001G025082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04AtanMagnitude = N3.frac (2067655259638749427579) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (2067655259638749427579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1923728250113749427578 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P04AtanShifted.lo = N3.frac (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a9e97bd44271dc3d
  have hBridge24 : q11EdgeS001G025082P04AtanShifted.hi = N3.frac (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031) (((455 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_0c9a4c9b86aa7fe0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt32 : (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt33 : ((157079632679489661923 : Int) * ((455 * 2 ^ 468 : Nat) : Int) - (24099807064976639131293435082473687932526414969973595196021958404222780994398316622034441204834319639139624520580805134103119125487512974440031 : Int) * 100000000000000000000) * (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) = (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533 : Int) * 100000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P04AtanShifted.hi) = N3.frac (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((455 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 455 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 454)
  have hInt42 : (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt43 : ((314159265358979323847 : Int) * ((455 * 2 ^ 468 : Nat) : Int) - (24099807064661199895084241961827866198279779242199034053073076969806574380111342763152561325390442269369251791975417922624973158720860129675681 : Int) * 200000000000000000000) * (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) = (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131 : Int) * 200000000000000000000 * ((455 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P04AtanShifted.lo) = N3.frac (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P04AtanPositive.lo = N3.frac (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0a3d952b52f8b7a
  have hBridge46 : q11EdgeS001G025082P04AtanPositive.hi = N3.frac (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_073ad48448270e34
  have hInt47 : (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt48 : (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt49 : (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533 : Int) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) = (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533 : Int) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P04AtanShifted.hi) = q11EdgeS001G025082P04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt52 : (((8678436279296875 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt53 : (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131 : Int) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) = (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131 : Int) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P04AtanShifted.lo) = q11EdgeS001G025082P04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P04AtanValue_exact : atanI q11EdgeS001G025082P04AtanArgument = q11EdgeS001G025082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P04AtanArgument q11EdgeS001G025082P04AtanMagnitude q11EdgeS001G025082P04AtanPositive q11EdgeS001G025082P04AtanValue
    q11EdgeS001G025082P04AtanMagnitude_exact q11EdgeS001G025082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04AtanArgument = N3.frac (2067655259638749427579) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (2067655259638749427579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067655259638749427579 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P04AtanPositive.lo = N3.frac (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_a0a3d952b52f8b7a
  have hBridge10 : q11EdgeS001G025082P04AtanPositive.hi = N3.frac (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131) (((8678436279296875 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_073ad48448270e34
  have hInt11 : 0 < ((8678436279296875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt12 : (1650696393718 : Int) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) ≤ (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 5025042958166629143875476328543235847529645338526951969521073701752861789670699057296060000572642153769835423783167900116269917615218669103311308142420164608 rfl
  have hInt13 : (9929944603927751555183754839954243899243475175332677887714525118965821525167816397006318431566777184889802310130669983410479420116248100456226448697546685533 : Int) * 1099511627776 < ((1650696393718 : Int)+1) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1589189432923393560123370323237605415088491043727642379040487110790955732161222044972278560922606292833103522833854319078894957205174700496688691857579835391 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P04AtanPositive.lo) = N3.frac (1650696393718) 1099511627776 := root129_rdn_cert (1650696393718 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((8678436279296875 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 8678436279296875 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8678436279296874)
  have hInt16 : ((1650696393720 : Int)-1) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) < (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 5026050854384551267443570604083245215281074586207354766209262190068062554573629498155214519925486281052900970493977479589444853313464632215661255390088134655 rfl
  have hInt17 : (9929944603933768081176016239348769897282028592242067345319823164662193652609151992261700328155808108641698292347886429719844250018680075198983240784050996131 : Int) * 1099511627776 ≤ (1650696393720 : Int) * ((8678436279296875 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1588181536705471436555276047697596047337061796047239582352298622475754967258291604113124041569762165550037976123044739605720021506928737384338744609911865344 rfl
  have hBridge18 : (rup q11EdgeS001G025082P04AtanPositive.hi) = N3.frac (1650696393720) 1099511627776 := root129_rup_cert (1650696393720 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P04AtanValue.lo = N3.frac (825348196859) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G025082P04AtanValue.hi = N3.frac (206337049215) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1650696393718 : Int) * 549755813888 = (825348196859 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P04AtanPositive.lo) = q11EdgeS001G025082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1650696393720 : Int) * 137438953472 = (206337049215 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P04AtanPositive.hi) = q11EdgeS001G025082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P04 : EV := ⟨⟨((-711747421711 : Rat) / 1099511627776), ((-711747420355 : Rat) / 1099511627776)⟩, ⟨((553234256351 : Rat) / 1099511627776), ((138308564293 : Rat) / 274877906944)⟩, ⟨((825348196859 : Rat) / 549755813888), ((206337049215 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G025082P04AtU_exact : edge q11EdgeS001G025082P04U q11EdgeS001G025082Y = q11EdgeS001G025082P04 := by
  refine q11Edge082_exact q11EdgeS001G025082P04U q11EdgeS001G025082Y q11EdgeS001G025082P04LogArgument q11EdgeS001G025082P04AtanArgument q11EdgeS001G025082P04LogValue q11EdgeS001G025082P04AtanValue q11EdgeS001G025082P04
    q11EdgeS001G025082P04LogArgument_exact q11EdgeS001G025082P04AtanArgument_exact q11EdgeS001G025082P04LogValue_exact q11EdgeS001G025082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P04U = N3.frac (2067655259638749427579) (1253160120374639605000) := rfl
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
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (2067655259638749427579 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2067655259638749427579 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P04LogValue.lo = N3.frac (553234256351) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G025082P04LogValue.hi = N3.frac (138308564293) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (553234256351 : Int) * (1099511627776 : Int) = (553234256351 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) = N3.frac (553234256351) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (138308564293 : Int) * (274877906944 : Int) = (138308564293 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) = N3.frac (138308564293) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P04AtanValue.lo = N3.frac (825348196859) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G025082P04AtanValue.hi = N3.frac (206337049215) (137438953472) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((553234256351 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-546277371425 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) - (1 : Rat)) = N3.frac (-546277371425) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (55114564952683523801716306739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2067655259638749427579 : Int) * (-546277371425 : Int) * (55114564952683523801716306739200 : Int) = (-45180531209941277294883180861203 : Int) * 1253160120374639605000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) - (1 : Rat))) = N3.frac (-45180531209941277294883180861203) (55114564952683523801716306739200) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (825348196859 : Int) * (2152912693464200148504543232 : Int) = (371218430596146462756171875 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.lo) = N3.frac (371218430596146462756171875) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (55114564952683523801716306739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (55114564952683523801716306739200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-45180531209941277294883180861203 : Int) * 2152912693464200148504543232 + (371218430596146462756171875 : Int) * 55114564952683523801716306739200) * (55114564952683523801716306739200 : Int) = (-35677339386679927848325180861203 : Int) * 55114564952683523801716306739200 * 2152912693464200148504543232 := rfl
  have hBridge57 : ((q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.lo)) = N3.frac (-35677339386679927848325180861203) (55114564952683523801716306739200) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((138308564293 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-136569342651 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) - (1 : Rat)) = N3.frac (-136569342651) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2067655259638749427579 : Int) * (-136569342651 : Int) * (344466030954272023760726917120000 : Int) = (-282378319637746741052166560371929 : Int) * 1253160120374639605000 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) - (1 : Rat))) = N3.frac (-282378319637746741052166560371929) (344466030954272023760726917120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538228173366050037126135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (206337049215 : Int) * (538228173366050037126135808 : Int) = (92804607649149058665234375 : Int) * 250632024074927921 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.hi) = N3.frac (92804607649149058665234375) (538228173366050037126135808) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538228173366050037126135808 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344466030954272023760726917120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-282378319637746741052166560371929 : Int) * 538228173366050037126135808 + (92804607649149058665234375 : Int) * 344466030954272023760726917120000) * (344466030954272023760726917120000 : Int) = (-222983370742291343506416560371929 : Int) * 344466030954272023760726917120000 * 538228173366050037126135808 := rfl
  have hBridge77 : ((q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.hi)) = N3.frac (-222983370742291343506416560371929) (344466030954272023760726917120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (55114564952683523801716306739200 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-711747421711 : Int) * 55114564952683523801716306739200 ≤ (-35677339386679927848325180861203 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30695815603429274219901639196672 rfl
  have hInt80 : (-35677339386679927848325180861203 : Int) * 1099511627776 < ((-711747421711 : Int)+1) * 55114564952683523801716306739200 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24418749349254249581814667542527 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.lo))) = N3.frac (-711747421711) 1099511627776 := root129_rdn_cert (-711747421711 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344466030954272023760726917120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-711747420355 : Int)-1) * 344466030954272023760726917120000 < (-222983370742291343506416560371929 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137109406822881248269982127620095 rfl
  have hInt84 : (-222983370742291343506416560371929 : Int) * 1099511627776 ≤ (-711747420355 : Int) * 344466030954272023760726917120000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 207356624131390775490744789499904 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.hi))) = N3.frac (-711747420355) 1099511627776 := root129_rup_cert (-711747420355 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P04.g.lo = N3.frac (-711747421711) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-711747421711 : Int) * 1099511627776 = (-711747421711 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.lo))) = q11EdgeS001G025082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P04.g.hi = N3.frac (-711747420355) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-711747420355 : Int) * 1099511627776 = (-711747420355 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P04AtanValue.hi))) = q11EdgeS001G025082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P04.l.lo = N3.frac (553234256351) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (553234256351 : Int) * 1099511627776 = (553234256351 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.lo) = q11EdgeS001G025082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P04.l.hi = N3.frac (138308564293) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (138308564293 : Int) * 274877906944 = (138308564293 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P04LogValue.hi) = q11EdgeS001G025082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P04.a.lo = N3.frac (825348196859) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (825348196859 : Int) * 549755813888 = (825348196859 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G025082P04AtanValue.lo = q11EdgeS001G025082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P04.a.hi = N3.frac (206337049215) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (206337049215 : Int) * 137438953472 = (206337049215 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G025082P04AtanValue.hi = q11EdgeS001G025082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P04_exact : edge (q11EdgeS001G025082X - pinnedEdge 4) q11EdgeS001G025082Y = q11EdgeS001G025082P04 := by
  rw [q11EdgeS001G025082P04U_exact]
  exact q11EdgeS001G025082P04AtU_exact

end Li2Lean.P0.Q11Data
end
