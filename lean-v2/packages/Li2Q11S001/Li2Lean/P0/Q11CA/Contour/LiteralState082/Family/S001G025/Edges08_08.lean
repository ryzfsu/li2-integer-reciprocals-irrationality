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
def q11EdgeS001G025082P08U : Rat := ((1441075199451429625079 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082P08LogArgument : Rat := ((2097412714544787115519844337840966505756241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082P08AtanArgument : Rat := ((1441075199451429625079 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082P08U_exact : q11EdgeS001G025082X - pinnedEdge 8 = q11EdgeS001G025082P08U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (40 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (1441075199451429625079 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 8) = N3.frac (1441075199451429625079) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P08U = N3.frac (1441075199451429625079) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1441075199451429625079 : Int) * 1253160120374639605000 = (1441075199451429625079 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 8) = q11EdgeS001G025082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P08LogArgument_exact : q11EdgeS001G025082P08U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P08LogArgument := by
  have hBridge1 : q11EdgeS001G025082P08U = N3.frac (1441075199451429625079) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1441075199451429625079 : Int) * (1441075199451429625079 : Int) * (1570410287297381224857460033634556025000000 : Int) = (2076697730473977674794219337840966505756241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082P08U * q11EdgeS001G025082P08U) = N3.frac (2076697730473977674794219337840966505756241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08U ^ 2) = (q11EdgeS001G025082P08U * q11EdgeS001G025082P08U) := pow_two q11EdgeS001G025082P08U
  have hBridge8 : (q11EdgeS001G025082P08U ^ 2) = N3.frac (2076697730473977674794219337840966505756241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2076697730473977674794219337840966505756241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (2097412714544787115519844337840966505756241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P08U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P08LogArgument = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2097412714544787115519844337840966505756241 : Int) * 1570410287297381224857460033634556025000000 = (2097412714544787115519844337840966505756241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P08U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P08AtanArgument_exact : q11EdgeS001G025082P08U / q11EdgeS001G025082Y = q11EdgeS001G025082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P08U = N3.frac (1441075199451429625079) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1441075199451429625079 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (1441075199451429625079 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P08U / q11EdgeS001G025082Y) = N3.frac (1441075199451429625079) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P08AtanArgument = N3.frac (1441075199451429625079) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1441075199451429625079 : Int) * 143927009525000000000 = (1441075199451429625079 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P08U / q11EdgeS001G025082Y) = q11EdgeS001G025082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P08LogK : Int := 1
def q11EdgeS001G025082P08LogDown : Rat := ((734244320271 : Rat) / 1099511627776)
def q11EdgeS001G025082P08LogUp : Rat := ((45890270017 : Rat) / 68719476736)
def q11EdgeS001G025082P08LogY : Rat := ((-365267307505 : Rat) / 1833755948047)
theorem q11EdgeS001G025082P08LogK_exact : logRed q11EdgeS001G025082P08LogArgument = q11EdgeS001G025082P08LogK := by
  have hBridge1 : q11EdgeS001G025082P08LogArgument = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (357627585301654731708126673542567414917361 : Int) * 2097412714544787115519844337840966505756241 + (-477641193865663678548960494068863833276393 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P08LogArgument.num = (2097412714544787115519844337840966505756241 : Int) ∧ q11EdgeS001G025082P08LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (357627585301654731708126673542567414917361) (-477641193865663678548960494068863833276393) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2097412714544787115519844337840966505756241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2097412714544787115519844337840966505756241 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2097412714544787115519844337840966505756241 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2097412714544787115519844337840966505756241 : Int) * 1 * (1570410287297381224857460033634556025000000 : Int) = (2097412714544787115519844337840966505756241 : Int) * 1570410287297381224857460033634556025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P08LogArgument / pow2z (0 : Int)) = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt41 : (4 : Int) * 1570410287297381224857460033634556025000000 < (2097412714544787115519844337840966505756241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10596994444836447129692878984675417268722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2097412714544787115519844337840966505756241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G025082P08LogDown_exact : rdn (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK) = q11EdgeS001G025082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogArgument = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140820574594762449714920067269112050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097412714544787115519844337840966505756241 : Int) * 1 * (3140820574594762449714920067269112050000000 : Int) = (2097412714544787115519844337840966505756241 : Int) * 1570410287297381224857460033634556025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK) = N3.frac (2097412714544787115519844337840966505756241) (3140820574594762449714920067269112050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140820574594762449714920067269112050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734244320271 : Int) * 3140820574594762449714920067269112050000000 ≤ (2097412714544787115519844337840966505756241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 714706072969497810551183775154050230950016 rfl
  have hInt18 : (2097412714544787115519844337840966505756241 : Int) * 1099511627776 < ((734244320271 : Int)+1) * 3140820574594762449714920067269112050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2426114501625264639163736292115061819049983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK)) = N3.frac (734244320271) 1099511627776 := root129_rdn_cert (734244320271 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P08LogDown = N3.frac (734244320271) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734244320271 : Int) * 1099511627776 = (734244320271 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK)) = q11EdgeS001G025082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P08LogUp_exact : rup (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK) = q11EdgeS001G025082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogArgument = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3140820574594762449714920067269112050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2097412714544787115519844337840966505756241 : Int) * 1 * (3140820574594762449714920067269112050000000 : Int) = (2097412714544787115519844337840966505756241 : Int) * 1570410287297381224857460033634556025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK) = N3.frac (2097412714544787115519844337840966505756241) (3140820574594762449714920067269112050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3140820574594762449714920067269112050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734244320272 : Int)-1) * 3140820574594762449714920067269112050000000 < (2097412714544787115519844337840966505756241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 714706072969497810551183775154050230950015 rfl
  have hInt18 : (2097412714544787115519844337840966505756241 : Int) * 1099511627776 ≤ (734244320272 : Int) * 3140820574594762449714920067269112050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2426114501625264639163736292115061819049984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK)) = N3.frac (734244320272) 1099511627776 := root129_rup_cert (734244320272 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P08LogUp = N3.frac (45890270017) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734244320272 : Int) * 68719476736 = (45890270017 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P08LogArgument / pow2z q11EdgeS001G025082P08LogK)) = q11EdgeS001G025082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P08LogY_exact : logCoordinate q11EdgeS001G025082P08LogDown = q11EdgeS001G025082P08LogY := by
  have hBridge1 : q11EdgeS001G025082P08LogDown = N3.frac (734244320271) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734244320271 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365267307505 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P08LogDown - (1 : Rat)) = N3.frac (-365267307505) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734244320271 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833755948047 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P08LogDown + (1 : Rat)) = N3.frac (1833755948047) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365267307505 : Int) * 1099511627776 * (1833755948047 : Int) = (-365267307505 : Int) * 1099511627776 * (1833755948047 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P08LogDown - (1 : Rat)) / (q11EdgeS001G025082P08LogDown + (1 : Rat))) = N3.frac (-365267307505) (1833755948047) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P08LogDown = ((q11EdgeS001G025082P08LogDown - (1 : Rat)) / (q11EdgeS001G025082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P08LogDown = N3.frac (-365267307505) (1833755948047) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt23 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365267307505 : Int) * 1833755948047 = (-365267307505 : Int) * 1833755948047 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P08LogDown = q11EdgeS001G025082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P08LogH0 : Rat := ((301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732 : Rat) / 297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957)
def q11EdgeS001G025082P08LogH1 : Rat := ((30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151 : Rat) / 88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373)
def q11EdgeS001G025082P08LogH2 : Rat := ((27120685069518636460876424292351985353524382610051787813502411095370994475872 : Rat) / 131750554662295071170458607397070434734882302141893481301655878515372893554985)
def q11EdgeS001G025082P08LogH3 : Rat := ((1155108600945549510984674436478531310803370912739119 : Rat) / 7836089304368063285706747792738774677431286543106933)
def q11EdgeS001G025082P08LogH4 : Rat := ((38190051500362839458181524 : Rat) / 332903426822777424548306691)
def q11EdgeS001G025082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P08LogP1 : Rat := ((133420205931952229325025 : Rat) / 3362660876997751763114209)
def q11EdgeS001G025082P08LogP2 : Rat := ((17800951350924540842038652004133987567091250625 : Rat) / 11307488173691289012563849628771680631213977695681)
def q11EdgeS001G025082P08LogP3 : Rat := ((2375006595025015474276110829688924995260365707546505500360226859390625 : Rat) / 38023248098786456326250680345474872939359971758122216825874712414249031329)
def q11EdgeS001G025082P08LogP4 : Rat := ((316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625 : Rat) / 127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761)
def q11EdgeS001G025082P08LogP5 : Rat := ((42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625 : Rat) / 429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049)
def q11EdgeS001G025082P08LogP6 : Rat := ((5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625 : Rat) / 1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241)
theorem q11EdgeS001G025082P08LogH6_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 6 0 = q11EdgeS001G025082P08LogH6 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P08LogH5_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 5 1 = q11EdgeS001G025082P08LogH5 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133420205931952229325025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3362660876997751763114209 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH6)) = q11EdgeS001G025082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 5 0 q11EdgeS001G025082P08LogH6 q11EdgeS001G025082P08LogH5 q11EdgeS001G025082P08LogH6_exact hBridge32
theorem q11EdgeS001G025082P08LogH4_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 4 2 = q11EdgeS001G025082P08LogH4 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH4 = N3.frac (38190051500362839458181524) (332903426822777424548306691) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36989269646975269394256299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133420205931952229325025 : Int) * (1 : Int) * (36989269646975269394256299 : Int) = (133420205931952229325025 : Int) * 3362660876997751763114209 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH5) = N3.frac (133420205931952229325025) (36989269646975269394256299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36989269646975269394256299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332903426822777424548306691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36989269646975269394256299 + (133420205931952229325025 : Int) * 9) * (332903426822777424548306691 : Int) = (38190051500362839458181524 : Int) * 9 * 36989269646975269394256299 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH5)) = N3.frac (38190051500362839458181524) (332903426822777424548306691) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332903426822777424548306691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332903426822777424548306691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38190051500362839458181524 : Int) * 332903426822777424548306691 = (38190051500362839458181524 : Int) * 332903426822777424548306691 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH5)) = q11EdgeS001G025082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 4 1 q11EdgeS001G025082P08LogH5 q11EdgeS001G025082P08LogH4 q11EdgeS001G025082P08LogH5_exact hBridge32
theorem q11EdgeS001G025082P08LogH3_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 3 3 = q11EdgeS001G025082P08LogH3 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH3 = N3.frac (1155108600945549510984674436478531310803370912739119) (7836089304368063285706747792738774677431286543106933) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P08LogH4 = N3.frac (38190051500362839458181524) (332903426822777424548306691) := rfl
  have hInt19 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332903426822777424548306691 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1119441329195437612243821113248396382490183791872419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133420205931952229325025 : Int) * (38190051500362839458181524 : Int) * (1119441329195437612243821113248396382490183791872419 : Int) = (5095324535730271248693331890019275473312445838100 : Int) * 3362660876997751763114209 * 332903426822777424548306691 := rfl
  have hBridge23 : ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH4) = N3.frac (5095324535730271248693331890019275473312445838100) (1119441329195437612243821113248396382490183791872419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1119441329195437612243821113248396382490183791872419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7836089304368063285706747792738774677431286543106933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1119441329195437612243821113248396382490183791872419 + (5095324535730271248693331890019275473312445838100 : Int) * 7) * (7836089304368063285706747792738774677431286543106933 : Int) = (1155108600945549510984674436478531310803370912739119 : Int) * 7 * 1119441329195437612243821113248396382490183791872419 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH4)) = N3.frac (1155108600945549510984674436478531310803370912739119) (7836089304368063285706747792738774677431286543106933) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7836089304368063285706747792738774677431286543106933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7836089304368063285706747792738774677431286543106933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1155108600945549510984674436478531310803370912739119 : Int) * 7836089304368063285706747792738774677431286543106933 = (1155108600945549510984674436478531310803370912739119 : Int) * 7836089304368063285706747792738774677431286543106933 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH4)) = q11EdgeS001G025082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 3 2 q11EdgeS001G025082P08LogH4 q11EdgeS001G025082P08LogH3 q11EdgeS001G025082P08LogH4_exact hBridge32
theorem q11EdgeS001G025082P08LogH2_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 2 4 = q11EdgeS001G025082P08LogH2 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH2 = N3.frac (27120685069518636460876424292351985353524382610051787813502411095370994475872) (131750554662295071170458607397070434734882302141893481301655878515372893554985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P08LogH3 = N3.frac (1155108600945549510984674436478531310803370912739119) (7836089304368063285706747792738774677431286543106933) := rfl
  have hInt19 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7836089304368063285706747792738774677431286543106933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26350110932459014234091721479414086946976460428378696260331175703074578710997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133420205931952229325025 : Int) * (1155108600945549510984674436478531310803370912739119 : Int) * (26350110932459014234091721479414086946976460428378696260331175703074578710997 : Int) = (154114827411924445356940562587579681309584436334618310634247078459283152975 : Int) * 3362660876997751763114209 * 7836089304368063285706747792738774677431286543106933 := rfl
  have hBridge23 : ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH3) = N3.frac (154114827411924445356940562587579681309584436334618310634247078459283152975) (26350110932459014234091721479414086946976460428378696260331175703074578710997) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26350110932459014234091721479414086946976460428378696260331175703074578710997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131750554662295071170458607397070434734882302141893481301655878515372893554985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26350110932459014234091721479414086946976460428378696260331175703074578710997 + (154114827411924445356940562587579681309584436334618310634247078459283152975 : Int) * 5) * (131750554662295071170458607397070434734882302141893481301655878515372893554985 : Int) = (27120685069518636460876424292351985353524382610051787813502411095370994475872 : Int) * 5 * 26350110932459014234091721479414086946976460428378696260331175703074578710997 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH3)) = N3.frac (27120685069518636460876424292351985353524382610051787813502411095370994475872) (131750554662295071170458607397070434734882302141893481301655878515372893554985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131750554662295071170458607397070434734882302141893481301655878515372893554985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131750554662295071170458607397070434734882302141893481301655878515372893554985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27120685069518636460876424292351985353524382610051787813502411095370994475872 : Int) * 131750554662295071170458607397070434734882302141893481301655878515372893554985 = (27120685069518636460876424292351985353524382610051787813502411095370994475872 : Int) * 131750554662295071170458607397070434734882302141893481301655878515372893554985 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH3)) = q11EdgeS001G025082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 2 3 q11EdgeS001G025082P08LogH3 q11EdgeS001G025082P08LogH2 q11EdgeS001G025082P08LogH3_exact hBridge32
theorem q11EdgeS001G025082P08LogH1_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 1 5 = q11EdgeS001G025082P08LogH1 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH1 = N3.frac (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151) (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P08LogH2 = N3.frac (27120685069518636460876424292351985353524382610051787813502411095370994475872) (131750554662295071170458607397070434734882302141893481301655878515372893554985) := rfl
  have hInt19 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131750554662295071170458607397070434734882302141893481301655878515372893554985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133420205931952229325025 : Int) * (27120685069518636460876424292351985353524382610051787813502411095370994475872 : Int) * (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) = (723689477398159727858084176045466309305552161749130001901971474479872657062732168753710919641659360 : Int) * 3362660876997751763114209 * 131750554662295071170458607397070434734882302141893481301655878515372893554985 := rfl
  have hBridge23 : ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH2) = N3.frac (723689477398159727858084176045466309305552161749130001901971474479872657062732168753710919641659360) (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 + (723689477398159727858084176045466309305552161749130001901971474479872657062732168753710919641659360 : Int) * 3) * (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) = (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151 : Int) * 3 * 88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH2)) = N3.frac (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151) (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151 : Int) * 88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 = (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151 : Int) * 88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH2)) = q11EdgeS001G025082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 1 4 q11EdgeS001G025082P08LogH2 q11EdgeS001G025082P08LogH1 q11EdgeS001G025082P08LogH2_exact hBridge32
theorem q11EdgeS001G025082P08LogH0_exact : hsum (q11EdgeS001G025082P08LogY ^ 2) 0 6 = q11EdgeS001G025082P08LogH0 := by
  have hBridge1 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt2 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge6 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge8 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P08LogH0 = N3.frac (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732) (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P08LogH1 = N3.frac (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151) (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373) := rfl
  have hInt19 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133420205931952229325025 : Int) * (30259185189775051487732521646414436624742813779180695466750294585900645585213969344961700518880078151 : Int) * (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) = (4037186719352866368548466932120277463399641205029267238412790970047592213428845882330031304686483501869363082667645980028775 : Int) * 3362660876997751763114209 * 88606487137130675279623312411106910946311784852294696394544969334262318784453711528623968797715256373 := rfl
  have hBridge23 : ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH1) = N3.frac (4037186719352866368548466932120277463399641205029267238412790970047592213428845882330031304686483501869363082667645980028775) (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 + (4037186719352866368548466932120277463399641205029267238412790970047592213428845882330031304686483501869363082667645980028775 : Int) * 1) * (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) = (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732 : Int) * 1 * 297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH1)) = N3.frac (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732) (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732 : Int) * 297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 = (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732 : Int) * 297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P08LogY ^ 2) * q11EdgeS001G025082P08LogH1)) = q11EdgeS001G025082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 0 5 q11EdgeS001G025082P08LogH1 q11EdgeS001G025082P08LogH0 q11EdgeS001G025082P08LogH1_exact hBridge32
theorem q11EdgeS001G025082P08LogP0_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P08LogP0 := by
  have hBridge1 : q11EdgeS001G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P08LogP1_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P08LogP1 := by
  have hBridge1 : q11EdgeS001G025082P08LogP1 = N3.frac (133420205931952229325025) (3362660876997751763114209) := rfl
  have hBridge2 : q11EdgeS001G025082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt4 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge8 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge10 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133420205931952229325025 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1 * 3362660876997751763114209 := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogP0 * (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133420205931952229325025 : Int) * 3362660876997751763114209 = (133420205931952229325025 : Int) * 3362660876997751763114209 := rfl
  have hBridge19 : (q11EdgeS001G025082P08LogP0 * (q11EdgeS001G025082P08LogY ^ 2)) = q11EdgeS001G025082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 0 q11EdgeS001G025082P08LogP0 q11EdgeS001G025082P08LogP1 q11EdgeS001G025082P08LogP0_exact hBridge19
theorem q11EdgeS001G025082P08LogP2_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P08LogP2 := by
  have hBridge1 : q11EdgeS001G025082P08LogP2 = N3.frac (17800951350924540842038652004133987567091250625) (11307488173691289012563849628771680631213977695681) := rfl
  have hBridge2 : q11EdgeS001G025082P08LogP1 = N3.frac (133420205931952229325025) (3362660876997751763114209) := rfl
  have hBridge3 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt4 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge8 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge10 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge9.trans hBridge8
  have hInt11 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11307488173691289012563849628771680631213977695681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133420205931952229325025 : Int) * (133420205931952229325025 : Int) * (11307488173691289012563849628771680631213977695681 : Int) = (17800951350924540842038652004133987567091250625 : Int) * 3362660876997751763114209 * 3362660876997751763114209 := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogP1 * (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (17800951350924540842038652004133987567091250625) (11307488173691289012563849628771680631213977695681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11307488173691289012563849628771680631213977695681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11307488173691289012563849628771680631213977695681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17800951350924540842038652004133987567091250625 : Int) * 11307488173691289012563849628771680631213977695681 = (17800951350924540842038652004133987567091250625 : Int) * 11307488173691289012563849628771680631213977695681 := rfl
  have hBridge19 : (q11EdgeS001G025082P08LogP1 * (q11EdgeS001G025082P08LogY ^ 2)) = q11EdgeS001G025082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 1 q11EdgeS001G025082P08LogP1 q11EdgeS001G025082P08LogP2 q11EdgeS001G025082P08LogP1_exact hBridge19
theorem q11EdgeS001G025082P08LogP3_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P08LogP3 := by
  have hBridge1 : q11EdgeS001G025082P08LogP3 = N3.frac (2375006595025015474276110829688924995260365707546505500360226859390625) (38023248098786456326250680345474872939359971758122216825874712414249031329) := rfl
  have hBridge2 : q11EdgeS001G025082P08LogP2 = N3.frac (17800951350924540842038652004133987567091250625) (11307488173691289012563849628771680631213977695681) := rfl
  have hBridge3 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt4 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge8 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge10 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge9.trans hBridge8
  have hInt11 : (11307488173691289012563849628771680631213977695681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38023248098786456326250680345474872939359971758122216825874712414249031329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17800951350924540842038652004133987567091250625 : Int) * (133420205931952229325025 : Int) * (38023248098786456326250680345474872939359971758122216825874712414249031329 : Int) = (2375006595025015474276110829688924995260365707546505500360226859390625 : Int) * 11307488173691289012563849628771680631213977695681 * 3362660876997751763114209 := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogP2 * (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (2375006595025015474276110829688924995260365707546505500360226859390625) (38023248098786456326250680345474872939359971758122216825874712414249031329) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38023248098786456326250680345474872939359971758122216825874712414249031329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38023248098786456326250680345474872939359971758122216825874712414249031329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2375006595025015474276110829688924995260365707546505500360226859390625 : Int) * 38023248098786456326250680345474872939359971758122216825874712414249031329 = (2375006595025015474276110829688924995260365707546505500360226859390625 : Int) * 38023248098786456326250680345474872939359971758122216825874712414249031329 := rfl
  have hBridge19 : (q11EdgeS001G025082P08LogP2 * (q11EdgeS001G025082P08LogY ^ 2)) = q11EdgeS001G025082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 2 q11EdgeS001G025082P08LogP2 q11EdgeS001G025082P08LogP3 q11EdgeS001G025082P08LogP2_exact hBridge19
theorem q11EdgeS001G025082P08LogP4_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P08LogP4 := by
  have hBridge1 : q11EdgeS001G025082P08LogP4 = N3.frac (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625) (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761) := rfl
  have hBridge2 : q11EdgeS001G025082P08LogP3 = N3.frac (2375006595025015474276110829688924995260365707546505500360226859390625) (38023248098786456326250680345474872939359971758122216825874712414249031329) := rfl
  have hBridge3 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt4 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge8 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge10 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge9.trans hBridge8
  have hInt11 : (38023248098786456326250680345474872939359971758122216825874712414249031329 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2375006595025015474276110829688924995260365707546505500360226859390625 : Int) * (133420205931952229325025 : Int) * (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 : Int) = (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625 : Int) * 38023248098786456326250680345474872939359971758122216825874712414249031329 * 3362660876997751763114209 := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogP3 * (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625) (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625 : Int) * 127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 = (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625 : Int) * 127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 := rfl
  have hBridge19 : (q11EdgeS001G025082P08LogP3 * (q11EdgeS001G025082P08LogY ^ 2)) = q11EdgeS001G025082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 3 q11EdgeS001G025082P08LogP3 q11EdgeS001G025082P08LogP4 q11EdgeS001G025082P08LogP3_exact hBridge19
theorem q11EdgeS001G025082P08LogP5_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P08LogP5 := by
  have hBridge1 : q11EdgeS001G025082P08LogP5 = N3.frac (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625) (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049) := rfl
  have hBridge2 : q11EdgeS001G025082P08LogP4 = N3.frac (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625) (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761) := rfl
  have hBridge3 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt4 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge8 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge10 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge9.trans hBridge8
  have hInt11 : (127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (316873868997982235601290934058935762803487969442179913979317327743180037387470285426562890625 : Int) * (133420205931952229325025 : Int) * (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 : Int) = (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625 : Int) * 127859288798168362596859036668263940759468665010526257423585814335154861160827866563670950646053761 * 3362660876997751763114209 := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogP4 * (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625) (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625 : Int) * 429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 = (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625 : Int) * 429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 := rfl
  have hBridge19 : (q11EdgeS001G025082P08LogP4 * (q11EdgeS001G025082P08LogY ^ 2)) = q11EdgeS001G025082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 4 q11EdgeS001G025082P08LogP4 q11EdgeS001G025082P08LogP5 q11EdgeS001G025082P08LogP4_exact hBridge19
theorem q11EdgeS001G025082P08LogP6_exact : (q11EdgeS001G025082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P08LogP6 := by
  have hBridge1 : q11EdgeS001G025082P08LogP6 = N3.frac (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625) (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241) := rfl
  have hBridge2 : q11EdgeS001G025082P08LogP5 = N3.frac (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625) (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049) := rfl
  have hBridge3 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hInt4 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge8 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge10 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge9.trans hBridge8
  have hInt11 : (429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42277376856165243087798004928880108955099526953040878171530018347544837969851739754303894138994109372420556650390625 : Int) * (133420205931952229325025 : Int) * (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 : Int) = (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625 : Int) * 429947428202357644194340959557609917055513673139779949876703721157786980395509558534844800616960338478711060632865796990049 * 3362660876997751763114209 := rfl
  have hBridge15 : (q11EdgeS001G025082P08LogP5 * (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625) (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625 : Int) * 1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 = (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625 : Int) * 1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 := rfl
  have hBridge19 : (q11EdgeS001G025082P08LogP5 * (q11EdgeS001G025082P08LogY ^ 2)) = q11EdgeS001G025082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08LogY ^ 2) 5 q11EdgeS001G025082P08LogP5 q11EdgeS001G025082P08LogP6 q11EdgeS001G025082P08LogP5_exact hBridge19
def q11EdgeS001G025082P08LogPositive : QI := ⟨((318163071959 : Rat) / 1099511627776), ((318163075521 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P08LogPositive_exact : logPos q11EdgeS001G025082P08LogArgument q11EdgeS001G025082P08LogK = q11EdgeS001G025082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P08LogArgument q11EdgeS001G025082P08LogK q11EdgeS001G025082P08LogDown q11EdgeS001G025082P08LogUp q11EdgeS001G025082P08LogY q11EdgeS001G025082P08LogH0 q11EdgeS001G025082P08LogP6 q11EdgeS001G025082P08LogPositive
    q11EdgeS001G025082P08LogDown_exact q11EdgeS001G025082P08LogUp_exact q11EdgeS001G025082P08LogY_exact q11EdgeS001G025082P08LogH0_exact q11EdgeS001G025082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08LogDown = N3.frac (734244320271) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P08LogUp = N3.frac (45890270017) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G025082P08LogY = N3.frac (-365267307505) (1833755948047) := rfl
  have hBridge7 : q11EdgeS001G025082P08LogH0 = N3.frac (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732) (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957) := rfl
  have hBridge8 : q11EdgeS001G025082P08LogP6 = N3.frac (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625) (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734244320271 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734244320270 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833755948047 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833755948046 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365267307505 : Int) * 1 < (0 : Int) * 1833755948047 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365267307504 rfl
  have hBridge16 : q11EdgeS001G025082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082P08LogY) = N3.frac (365267307505) (1833755948047) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365267307505) (1833755948047))
  have hInt18 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365267307505 : Int) * (301990754463586713795226751905543949982870616690896772502968469732393969627516969946977478132239998067616128101243643294132732 : Int) * (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) = (-110307349774317879513073515589484666692685541029462776936053812559061633163741871371228466050238320428624546045454433628044511781729753660 : Int) * 1833755948047 * 297953567744233847426678284973423672519470975485867505264555678762346377414088124064647446827553514565746765018575997314103957 := rfl
  have hBridge22 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0) = N3.frac (-110307349774317879513073515589484666692685541029462776936053812559061633163741871371228466050238320428624546045454433628044511781729753660) (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-110307349774317879513073515589484666692685541029462776936053812559061633163741871371228466050238320428624546045454433628044511781729753660 : Int) * (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) = (-220614699548635759026147031178969333385371082058925553872107625118123266327483742742456932100476640857249092090908867256089023563459507320 : Int) * 1 * 546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) = N3.frac (-220614699548635759026147031178969333385371082058925553872107625118123266327483742742456932100476640857249092090908867256089023563459507320) (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2651184561874172566355019044670305942622031398623890748548449478481676239219888822566057489616764240047475962692893886857202484599965559954789466031345576261327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365267307505 : Int) * (5640656326412317857766257916877496087046065247954861812888808699570149895736255574483799813025380766118991254532919812101433114746337890625 : Int) * (2651184561874172566355019044670305942622031398623890748548449478481676239219888822566057489616764240047475962692893886857202484599965559954789466031345576261327 : Int) = (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * 1833755948047 * 1445767395981867865627161011387666607359689430208727723962446978498057600427469814726930286322157040163740797750474737308353189835964453014823506241 := rfl
  have hBridge32 : ((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) = N3.frac (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625) (2651184561874172566355019044670305942622031398623890748548449478481676239219888822566057489616764240047475962692893886857202484599965559954789466031345576261327) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833755948047 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365267307505 : Int) * (-365267307505 : Int) * (3362660876997751763114209 : Int) = (133420205931952229325025 : Int) * 1833755948047 * 1833755948047 := rfl
  have hBridge37 : (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) = N3.frac (133420205931952229325025) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082P08LogY ^ 2) = (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogY) := pow_two q11EdgeS001G025082P08LogY
  have hBridge39 : (q11EdgeS001G025082P08LogY ^ 2) = N3.frac (133420205931952229325025) (3362660876997751763114209) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3362660876997751763114209 - (133420205931952229325025 : Int) * 1) * (3362660876997751763114209 : Int) = (3229240671065799533789184 : Int) * 1 * 3362660876997751763114209 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2)) = N3.frac (3229240671065799533789184) (3362660876997751763114209) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2651184561874172566355019044670305942622031398623890748548449478481676239219888822566057489616764240047475962692893886857202484599965559954789466031345576261327 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3362660876997751763114209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2545993582721771661005392125838013686809501201418172163613050479936550000531503469790134024971914690689834514997138364389872447464668944666522986635413791178752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3229240671065799533789184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * 3362660876997751763114209 * (2545993582721771661005392125838013686809501201418172163613050479936550000531503469790134024971914690689834514997138364389872447464668944666522986635413791178752 : Int) = (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * 2651184561874172566355019044670305942622031398623890748548449478481676239219888822566057489616764240047475962692893886857202484599965559954789466031345576261327 * (3229240671065799533789184 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))) = N3.frac (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625) (2545993582721771661005392125838013686809501201418172163613050479936550000531503469790134024971914690689834514997138364389872447464668944666522986635413791178752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2545993582721771661005392125838013686809501201418172163613050479936550000531503469790134024971914690689834514997138364389872447464668944666522986635413791178752 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * (1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 : Int) = (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * 1 * 2545993582721771661005392125838013686809501201418172163613050479936550000531503469790134024971914690689834514997138364389872447464668944666522986635413791178752 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2)))) = N3.frac (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625) (1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G025082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G025082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G025082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((45890270017 : Int) * 1099511627776 - (734244320271 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G025082P08LogUp - q11EdgeS001G025082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734244320271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734244320271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734244320271 : Int) = (1 : Int) * 1099511627776 * (734244320271 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082P08LogUp - q11EdgeS001G025082P08LogDown) / q11EdgeS001G025082P08LogDown) = N3.frac (1) (734244320271) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-220614699548635759026147031178969333385371082058925553872107625118123266327483742742456932100476640857249092090908867256089023563459507320 : Int) * 1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 - (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * 546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979) * (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 : Int) = (-1542030223534756938481245757932779418772742253733955700262500966138496074548179413614790661542403229807419905177089020455458900343408214245412572985719577140115 : Int) * 546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 * 1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) = N3.frac (-1542030223534756938481245757932779418772742253733955700262500966138496074548179413614790661542403229807419905177089020455458900343408214245412572985719577140115) (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-1542030223534756938481245757932779418772742253733955700262500966138496074548179413614790661542403229807419905177089020455458900343408214245412572985719577140115 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128) * (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 : Int) = (526949017928222625417574760394852904204866476126819599307595890975633665379955074365489751136953212628900638698665181436261183458859711515189549444533900042791764109689221713 : Int) * 3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogK : Rat) * L2.lo)) = N3.frac (526949017928222625417574760394852904204866476126819599307595890975633665379955074365489751136953212628900638698665181436261183458859711515189549444533900042791764109689221713) (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (347180943098423408318917108068820048201295618375205295038143247264075000072477745880472821587079276003159252045064322416800788290636674272707679995738244251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-220614699548635759026147031178969333385371082058925553872107625118123266327483742742456932100476640857249092090908867256089023563459507320 : Int) * 1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 + (2060347348909671760372510582937233092641489362025022582168238259639009103284838553302244537945203260667698063989881746152360989775240552367554931640625 : Int) * 546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979) * (347180943098423408318917108068820048201295618375205295038143247264075000072477745880472821587079276003159252045064322416800788290636674272707679995738244251648 : Int) = (-140184564652061167729383199608883265559031245262274502555669588466278774246738617627796303793539636557836394651900057865106220311749297781269932616399089754215 : Int) * 546374127092813578105574789781508560800334959718986863566636062255064064921167236238171333974078417624137782599162163520643227312849121979 * 1272996791360885830502696062919006843404750600709086081806525239968275000265751734895067012485957345344917257498569182194936223732334472333261493317706895589376 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) = N3.frac (-140184564652061167729383199608883265559031245262274502555669588466278774246738617627796303793539636557836394651900057865106220311749297781269932616399089754215) (347180943098423408318917108068820048201295618375205295038143247264075000072477745880472821587079276003159252045064322416800788290636674272707679995738244251648) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (347180943098423408318917108068820048201295618375205295038143247264075000072477745880472821587079276003159252045064322416800788290636674272707679995738244251648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734244320271 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-140184564652061167729383199608883265559031245262274502555669588466278774246738617627796303793539636557836394651900057865106220311749297781269932616399089754215 : Int) * 734244320271 + (1 : Int) * 347180943098423408318917108068820048201295618375205295038143247264075000072477745880472821587079276003159252045064322416800788290636674272707679995738244251648) * (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 : Int) = (-1542030211167471592158673978728931718106116204473154113767026402671112292940491474742810112906129500852707524790369155478124198333602688391880075053052994495597 : Int) * 347180943098423408318917108068820048201295618375205295038143247264075000072477745880472821587079276003159252045064322416800788290636674272707679995738244251648 * 734244320271 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogUp - q11EdgeS001G025082P08LogDown) / q11EdgeS001G025082P08LogDown)) = N3.frac (-1542030211167471592158673978728931718106116204473154113767026402671112292940491474742810112906129500852707524790369155478124198333602688391880075053052994495597) (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-1542030211167471592158673978728931718106116204473154113767026402671112292940491474742810112906129500852707524790369155478124198333602688391880075053052994495597 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128) * (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 : Int) = (526949023825403824647001511330374200781430376811919490505605770693227354274755029062090366465298980679760844074421319767373784635265252649126100826533672143964108546312375727 : Int) * 3818990374082657491508088188757020530214251802127258245419575719904825000797255204685201037457872036034751772495707546584808671197003416999784479953120686768128 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogUp - q11EdgeS001G025082P08LogDown) / q11EdgeS001G025082P08LogDown)) + ((q11EdgeS001G025082P08LogK : Rat) * L2.hi)) = N3.frac (526949023825403824647001511330374200781430376811919490505605770693227354274755029062090366465298980679760844074421319767373784635265252649126100826533672143964108546312375727) (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318163071959 : Int) * 1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 ≤ (526949017928222625417574760394852904204866476126819599307595890975633665379955074365489751136953212628900638698665181436261183458859711515189549444533900042791764109689221713 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 870103203631838952351070321736305001329141125989154458551235610484929352323028240594086267688038409930923453655005823273861159565957870952110059861486435651011579143193100288 rfl
  have hInt115 : (526949017928222625417574760394852904204866476126819599307595890975633665379955074365489751136953212628900638698665181436261183458859711515189549444533900042791764109689221713 : Int) * 1099511627776 < ((318163071959 : Int)+1) * 1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 950933313550824722722595387166540634187145629633355614833800724461142749650150243695655743123706297193191428096868884226982208581416957863247377249948828348988420856806899711 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogK : Rat) * L2.lo))) = N3.frac (318163071959) 1099511627776 := root129_rdn_cert (318163071959 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318163075521 : Int)-1) * 1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 < (526949023825403824647001511330374200781430376811919490505605770693227354274755029062090366465298980679760844074421319767373784635265252649126100826533672143964108546312375727 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 178365170937255815501432536714827582986187314515120714458250930028206836184844458255457910027375510677126918494616597385776243644894904190708315061547521076673317767481393151 rfl
  have hInt119 : (526949023825403824647001511330374200781430376811919490505605770693227354274755029062090366465298980679760844074421319767373784635265252649126100826533672143964108546312375727 : Int) * 1099511627776 ≤ (318163075521 : Int) * 1821036517182663675073665708902845635516286755622510073385036334946072101973178484289742010811744707124114881751874707500843368147374828815357437111435264000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1642671346245407859572233172188018052530099441107389358926785404917865265788334026034284100784369196446987963257258110115067124502479924624649122049887742923326682232518606848 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogUp - q11EdgeS001G025082P08LogDown) / q11EdgeS001G025082P08LogDown)) + ((q11EdgeS001G025082P08LogK : Rat) * L2.hi))) = N3.frac (318163075521) 1099511627776 := root129_rup_cert (318163075521 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082P08LogPositive.lo = N3.frac (318163071959) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G025082P08LogPositive.hi = N3.frac (318163075521) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318163071959 : Int) * 1099511627776 = (318163071959 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogK : Rat) * L2.lo))) = q11EdgeS001G025082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318163075521 : Int) * 1099511627776 = (318163075521 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082P08LogY * q11EdgeS001G025082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082P08LogY) * q11EdgeS001G025082P08LogP6) / ((1 : Rat) - (q11EdgeS001G025082P08LogY ^ 2))))) + ((q11EdgeS001G025082P08LogUp - q11EdgeS001G025082P08LogDown) / q11EdgeS001G025082P08LogDown)) + ((q11EdgeS001G025082P08LogK : Rat) * L2.hi))) = q11EdgeS001G025082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082P08LogValue : QI := ⟨((318163071959 : Rat) / 1099511627776), ((318163075521 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G025082P08LogValue_exact : logI q11EdgeS001G025082P08LogArgument = q11EdgeS001G025082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P08LogArgument q11EdgeS001G025082P08LogK q11EdgeS001G025082P08LogPositive q11EdgeS001G025082P08LogValue q11EdgeS001G025082P08LogK_exact q11EdgeS001G025082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08LogArgument = N3.frac (2097412714544787115519844337840966505756241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (2097412714544787115519844337840966505756241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2097412714544787115519844337840966505756240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P08LogPositive.lo = N3.frac (318163071959) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G025082P08LogPositive.hi = N3.frac (318163075521) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G025082P08LogValue.lo = N3.frac (318163071959) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G025082P08LogValue.hi = N3.frac (318163075521) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (318163071959 : Int) * 1099511627776 = (318163071959 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G025082P08LogPositive.lo = q11EdgeS001G025082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (318163075521 : Int) * 1099511627776 = (318163075521 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G025082P08LogPositive.hi = q11EdgeS001G025082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P08AtanMagnitude : Rat := ((1441075199451429625079 : Rat) / 143927009525000000000)
def q11EdgeS001G025082P08AtanReduced : Rat := ((143927009525000000000 : Rat) / 1441075199451429625079)
def q11EdgeS001G025082P08AtanRatio : Rat := ((143927009525000000000 : Rat) / 1441075199451429625079)
def q11EdgeS001G025082P08AtanDown : Rat := ((214479369 : Rat) / 2147483648)
def q11EdgeS001G025082P08AtanUp : Rat := ((109813436929 : Rat) / 1099511627776)
def q11EdgeS001G025082P08AtanIndex : Nat := 0
theorem q11EdgeS001G025082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P08AtanArgument = q11EdgeS001G025082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P08AtanArgument = N3.frac (1441075199451429625079) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (1441075199451429625079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1441075199451429625079 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P08AtanMagnitude = N3.frac (1441075199451429625079) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1441075199451429625079 : Int) * 143927009525000000000 = (1441075199451429625079 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082P08AtanArgument = q11EdgeS001G025082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P08AtanMagnitude = q11EdgeS001G025082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P08AtanMagnitude = N3.frac (1441075199451429625079) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (1441075199451429625079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297148189926429625078 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (1441075199451429625079 : Int) = (143927009525000000000 : Int) * 1 * (1441075199451429625079 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P08AtanMagnitude) = N3.frac (143927009525000000000) (1441075199451429625079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P08AtanReduced = N3.frac (143927009525000000000) (1441075199451429625079) := rfl
  have hInt14 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 1441075199451429625079 = (143927009525000000000 : Int) * 1441075199451429625079 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P08AtanMagnitude) = q11EdgeS001G025082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P08AtanIndex_exact : atIdx q11EdgeS001G025082P08AtanReduced = q11EdgeS001G025082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P08AtanReduced = N3.frac (143927009525000000000) (1441075199451429625079) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1441075199451429625079 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1441075199451429625078 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 1441075199451429625079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 289659123251429625078 rfl
  have hBridge13 : q11EdgeS001G025082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P08AtanIndex]
theorem q11EdgeS001G025082P08AtanRatio_exact : (q11EdgeS001G025082P08AtanReduced - (q11EdgeS001G025082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P08AtanReduced * ((q11EdgeS001G025082P08AtanIndex : Rat) / 4)) = q11EdgeS001G025082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P08AtanReduced = N3.frac (143927009525000000000) (1441075199451429625079) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 1441075199451429625079) * (1441075199451429625079 : Int) = (143927009525000000000 : Int) * 1441075199451429625079 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P08AtanReduced - ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (1441075199451429625079) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1441075199451429625079 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P08AtanReduced * ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P08AtanReduced * ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (1441075199451429625079 : Int) = (143927009525000000000 : Int) * 1441075199451429625079 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P08AtanReduced - ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P08AtanReduced * ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (1441075199451429625079) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P08AtanRatio = N3.frac (143927009525000000000) (1441075199451429625079) := rfl
  have hInt35 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1441075199451429625079 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 1441075199451429625079 = (143927009525000000000 : Int) * 1441075199451429625079 := rfl
  have hBridge38 : ((q11EdgeS001G025082P08AtanReduced - ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P08AtanReduced * ((q11EdgeS001G025082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P08AtanDown_exact : rdn q11EdgeS001G025082P08AtanRatio = q11EdgeS001G025082P08AtanDown := by
  have hBridge1 : q11EdgeS001G025082P08AtanRatio = N3.frac (143927009525000000000) (1441075199451429625079) := rfl
  have hInt2 : 0 < (1441075199451429625079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (109813436928 : Int) * 1441075199451429625079 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300019233356546482688 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((109813436928 : Int)+1) * 1441075199451429625079 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1141055966094883142390 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P08AtanRatio) = N3.frac (109813436928) 1099511627776 := root129_rdn_cert (109813436928 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109813436928 : Int) * 2147483648 = (214479369 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P08AtanRatio) = q11EdgeS001G025082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P08AtanUp_exact : rup q11EdgeS001G025082P08AtanRatio = q11EdgeS001G025082P08AtanUp := by
  have hBridge1 : q11EdgeS001G025082P08AtanRatio = N3.frac (143927009525000000000) (1441075199451429625079) := rfl
  have hInt2 : 0 < (1441075199451429625079 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((109813436929 : Int)-1) * 1441075199451429625079 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 300019233356546482687 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (109813436929 : Int) * 1441075199451429625079 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1141055966094883142391 rfl
  have hBridge5 : (rup q11EdgeS001G025082P08AtanRatio) = N3.frac (109813436929) 1099511627776 := root129_rup_cert (109813436929 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P08AtanUp = N3.frac (109813436929) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (109813436929 : Int) * 1099511627776 = (109813436929 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P08AtanRatio) = q11EdgeS001G025082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P08AtanH0 : Rat := ((800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253 : Rat) / (385 * 2 ^ 310))
def q11EdgeS001G025082P08AtanH1 : Rat := ((173105588641036228048365489916849129926408701481474368246098595569982089189801 : Rat) / (1155 * 2 ^ 248))
def q11EdgeS001G025082P08AtanH2 : Rat := ((7498743296732579506388455073201395139320037886797623298573 : Rat) / (385 * 2 ^ 186))
def q11EdgeS001G025082P08AtanH3 : Rat := ((232143930279588212841605545574056684391 : Rat) / (77 * 2 ^ 124))
def q11EdgeS001G025082P08AtanH4 : Rat := ((50314533605161523495 : Rat) / 456556915824311402496)
def q11EdgeS001G025082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P08AtanP1 : Rat := ((46001399726638161 : Rat) / 4611686018427387904)
def q11EdgeS001G025082P08AtanP2 : Rat := ((2116128776809945473577495021461921 : Rat) / (1 * 2 ^ 124))
def q11EdgeS001G025082P08AtanP3 : Rat := ((97344885735076171718640531333408464609224806967281 : Rat) / (1 * 2 ^ 186))
def q11EdgeS001G025082P08AtanP4 : Rat := ((4478001000043156023912581431993289918637134011480570596404053010241 : Rat) / (1 * 2 ^ 248))
def q11EdgeS001G025082P08AtanP5 : Rat := ((205994313979270649102776013425024891376255088696914993165645513142961619467034406801 : Rat) / (1 * 2 ^ 310))
def q11EdgeS001G025082P08AtanP6 : Rat := ((9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961 : Rat) / (1 * 2 ^ 372))
theorem q11EdgeS001G025082P08AtanH6_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 6 0 = q11EdgeS001G025082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P08AtanH5_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 5 1 = q11EdgeS001G025082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46001399726638161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4611686018427387904 * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH6)) = q11EdgeS001G025082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P08AtanDown ^ 2) 5 0 q11EdgeS001G025082P08AtanH6 q11EdgeS001G025082P08AtanH5 q11EdgeS001G025082P08AtanH6_exact hBridge33
theorem q11EdgeS001G025082P08AtanH4_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 4 2 = q11EdgeS001G025082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH4 = N3.frac (50314533605161523495) (456556915824311402496) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (50728546202701266944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-46001399726638161 : Int) * (1 : Int) * (50728546202701266944 : Int) = (-46001399726638161 : Int) * 4611686018427387904 * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH5) = N3.frac (-46001399726638161) (50728546202701266944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (50728546202701266944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 50728546202701266944 + (-46001399726638161 : Int) * 9) * (456556915824311402496 : Int) = (50314533605161523495 : Int) * 9 * 50728546202701266944 := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH5)) = N3.frac (50314533605161523495) (456556915824311402496) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (50314533605161523495 : Int) * 456556915824311402496 = (50314533605161523495 : Int) * 456556915824311402496 := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH5)) = q11EdgeS001G025082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P08AtanDown ^ 2) 4 1 q11EdgeS001G025082P08AtanH5 q11EdgeS001G025082P08AtanH4 q11EdgeS001G025082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_3ddf099c5bb5e628 : q11EdgeS001G025082P08AtanH3 = N3.frac (232143930279588212841605545574056684391) (((77 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanH3_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 3 3 = q11EdgeS001G025082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH3 = N3.frac (232143930279588212841605545574056684391) (((77 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_3ddf099c5bb5e628
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P08AtanH4 = N3.frac (50314533605161523495) (456556915824311402496) := rfl
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (456556915824311402496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-46001399726638161 : Int) * (50314533605161523495 : Int) * (((11 * 2 ^ 124 : Nat) : Int) : Int) = (-257170996936711541352071005040565855 : Int) * 4611686018427387904 * 456556915824311402496 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH4) = N3.frac (-257170996936711541352071005040565855) (((11 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 124 : Nat) : Int) + (-257170996936711541352071005040565855 : Int) * 7) * (((77 * 2 ^ 124 : Nat) : Int) : Int) = (232143930279588212841605545574056684391 : Int) * 7 * ((11 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH4)) = N3.frac (232143930279588212841605545574056684391) (((77 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (232143930279588212841605545574056684391 : Int) * ((77 * 2 ^ 124 : Nat) : Int) = (232143930279588212841605545574056684391 : Int) * ((77 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH4)) = q11EdgeS001G025082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P08AtanDown ^ 2) 3 2 q11EdgeS001G025082P08AtanH4 q11EdgeS001G025082P08AtanH3 q11EdgeS001G025082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_8bd7757fa1178090 : q11EdgeS001G025082P08AtanH2 = N3.frac (7498743296732579506388455073201395139320037886797623298573) (((385 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanH2_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 2 4 = q11EdgeS001G025082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH2 = N3.frac (7498743296732579506388455073201395139320037886797623298573) (((385 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_8bd7757fa1178090
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P08AtanH3 = N3.frac (232143930279588212841605545574056684391) (((77 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_3ddf099c5bb5e628
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((77 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-46001399726638161 : Int) * (232143930279588212841605545574056684391 : Int) * (((77 * 2 ^ 186 : Nat) : Int) : Int) = (-10678945730904157520295815319065703510621701464633644951 : Int) * 4611686018427387904 * ((77 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH3) = N3.frac (-10678945730904157520295815319065703510621701464633644951) (((77 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 186 : Nat) : Int) + (-10678945730904157520295815319065703510621701464633644951 : Int) * 5) * (((385 * 2 ^ 186 : Nat) : Int) : Int) = (7498743296732579506388455073201395139320037886797623298573 : Int) * 5 * ((77 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH3)) = N3.frac (7498743296732579506388455073201395139320037886797623298573) (((385 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (7498743296732579506388455073201395139320037886797623298573 : Int) * ((385 * 2 ^ 186 : Nat) : Int) = (7498743296732579506388455073201395139320037886797623298573 : Int) * ((385 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH3)) = q11EdgeS001G025082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P08AtanDown ^ 2) 2 3 q11EdgeS001G025082P08AtanH3 q11EdgeS001G025082P08AtanH2 q11EdgeS001G025082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b013403363eee339 : q11EdgeS001G025082P08AtanH1 = N3.frac (173105588641036228048365489916849129926408701481474368246098595569982089189801) (((1155 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanH1_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 1 5 = q11EdgeS001G025082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH1 = N3.frac (173105588641036228048365489916849129926408701481474368246098595569982089189801) (((1155 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_b013403363eee339
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P08AtanH2 = N3.frac (7498743296732579506388455073201395139320037886797623298573) (((385 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_8bd7757fa1178090
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((385 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-46001399726638161 : Int) * (7498743296732579506388455073201395139320037886797623298573 : Int) * (((385 * 2 ^ 248 : Nat) : Int) : Int) = (-344952687840443825121437252124306331182703798195545422122303876472838644253 : Int) * 4611686018427387904 * ((385 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH2) = N3.frac (-344952687840443825121437252124306331182703798195545422122303876472838644253) (((385 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 248 : Nat) : Int) + (-344952687840443825121437252124306331182703798195545422122303876472838644253 : Int) * 3) * (((1155 * 2 ^ 248 : Nat) : Int) : Int) = (173105588641036228048365489916849129926408701481474368246098595569982089189801 : Int) * 3 * ((385 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH2)) = N3.frac (173105588641036228048365489916849129926408701481474368246098595569982089189801) (((1155 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (173105588641036228048365489916849129926408701481474368246098595569982089189801 : Int) * ((1155 * 2 ^ 248 : Nat) : Int) = (173105588641036228048365489916849129926408701481474368246098595569982089189801 : Int) * ((1155 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH2)) = q11EdgeS001G025082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P08AtanDown ^ 2) 1 4 q11EdgeS001G025082P08AtanH2 q11EdgeS001G025082P08AtanH1 q11EdgeS001G025082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_409318107b5b2077 : q11EdgeS001G025082P08AtanH0 = N3.frac (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253) (((385 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanH0_exact : hsum (-q11EdgeS001G025082P08AtanDown ^ 2) 0 6 = q11EdgeS001G025082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt2 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge6 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge8 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (-46001399726638161) (4611686018427387904) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (46001399726638161) (4611686018427387904))
  have hBridge10 : q11EdgeS001G025082P08AtanH0 = N3.frac (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253) (((385 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_409318107b5b2077
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P08AtanH1 = N3.frac (173105588641036228048365489916849129926408701481474368246098595569982089189801) (((1155 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_b013403363eee339
  have hInt20 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (((1155 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-46001399726638161 : Int) * (173105588641036228048365489916849129926408701481474368246098595569982089189801 : Int) * (((385 * 2 ^ 310 : Nat) : Int) : Int) = (-2654366459330433962950968694312124099196953999365625900286074066378752472442718207804659531987 : Int) * 4611686018427387904 * ((1155 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH1) = N3.frac (-2654366459330433962950968694312124099196953999365625900286074066378752472442718207804659531987) (((385 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 310 : Nat) : Int) + (-2654366459330433962950968694312124099196953999365625900286074066378752472442718207804659531987 : Int) * 1) * (((385 * 2 ^ 310 : Nat) : Int) : Int) = (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253 : Int) * 1 * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH1)) = N3.frac (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253) (((385 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253 : Int) * ((385 * 2 ^ 310 : Nat) : Int) = (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253 : Int) * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P08AtanDown ^ 2)) * q11EdgeS001G025082P08AtanH1)) = q11EdgeS001G025082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P08AtanDown ^ 2) 0 5 q11EdgeS001G025082P08AtanH1 q11EdgeS001G025082P08AtanH0 q11EdgeS001G025082P08AtanH1_exact hBridge33
theorem q11EdgeS001G025082P08AtanP0_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P08AtanP1_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP1 = N3.frac (46001399726638161) (4611686018427387904) := rfl
  have hBridge2 : q11EdgeS001G025082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge10 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (46001399726638161 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 1 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G025082P08AtanP0 * (q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46001399726638161 : Int) * 4611686018427387904 = (46001399726638161 : Int) * 4611686018427387904 := rfl
  have hBridge19 : (q11EdgeS001G025082P08AtanP0 * (q11EdgeS001G025082P08AtanDown ^ 2)) = q11EdgeS001G025082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08AtanDown ^ 2) 0 q11EdgeS001G025082P08AtanP0 q11EdgeS001G025082P08AtanP1 q11EdgeS001G025082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b95df22e82fb2976 : q11EdgeS001G025082P08AtanP2 = N3.frac (2116128776809945473577495021461921) (((1 * 2 ^ 124 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanP2_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP2 = N3.frac (2116128776809945473577495021461921) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_b95df22e82fb2976
  have hBridge2 : q11EdgeS001G025082P08AtanP1 = N3.frac (46001399726638161) (4611686018427387904) := rfl
  have hBridge3 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge10 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (46001399726638161 : Int) * (46001399726638161 : Int) * (((1 * 2 ^ 124 : Nat) : Int) : Int) = (2116128776809945473577495021461921 : Int) * 4611686018427387904 * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G025082P08AtanP1 * (q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (2116128776809945473577495021461921) (((1 * 2 ^ 124 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2116128776809945473577495021461921 : Int) * ((1 * 2 ^ 124 : Nat) : Int) = (2116128776809945473577495021461921 : Int) * ((1 * 2 ^ 124 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P08AtanP1 * (q11EdgeS001G025082P08AtanDown ^ 2)) = q11EdgeS001G025082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08AtanDown ^ 2) 1 q11EdgeS001G025082P08AtanP1 q11EdgeS001G025082P08AtanP2 q11EdgeS001G025082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_cb931807eacc7998 : q11EdgeS001G025082P08AtanP3 = N3.frac (97344885735076171718640531333408464609224806967281) (((1 * 2 ^ 186 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanP3_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP3 = N3.frac (97344885735076171718640531333408464609224806967281) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_cb931807eacc7998
  have hBridge2 : q11EdgeS001G025082P08AtanP2 = N3.frac (2116128776809945473577495021461921) (((1 * 2 ^ 124 : Nat) : Int)) := root158SharedFracBridge_b95df22e82fb2976
  have hBridge3 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge10 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 124 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 124 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2116128776809945473577495021461921 : Int) * (46001399726638161 : Int) * (((1 * 2 ^ 186 : Nat) : Int) : Int) = (97344885735076171718640531333408464609224806967281 : Int) * ((1 * 2 ^ 124 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G025082P08AtanP2 * (q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (97344885735076171718640531333408464609224806967281) (((1 * 2 ^ 186 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (97344885735076171718640531333408464609224806967281 : Int) * ((1 * 2 ^ 186 : Nat) : Int) = (97344885735076171718640531333408464609224806967281 : Int) * ((1 * 2 ^ 186 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P08AtanP2 * (q11EdgeS001G025082P08AtanDown ^ 2)) = q11EdgeS001G025082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08AtanDown ^ 2) 2 q11EdgeS001G025082P08AtanP2 q11EdgeS001G025082P08AtanP3 q11EdgeS001G025082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4948363becfa9b17 : q11EdgeS001G025082P08AtanP4 = N3.frac (4478001000043156023912581431993289918637134011480570596404053010241) (((1 * 2 ^ 248 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanP4_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP4 = N3.frac (4478001000043156023912581431993289918637134011480570596404053010241) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_4948363becfa9b17
  have hBridge2 : q11EdgeS001G025082P08AtanP3 = N3.frac (97344885735076171718640531333408464609224806967281) (((1 * 2 ^ 186 : Nat) : Int)) := root158SharedFracBridge_cb931807eacc7998
  have hBridge3 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge10 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 186 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 186 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (97344885735076171718640531333408464609224806967281 : Int) * (46001399726638161 : Int) * (((1 * 2 ^ 248 : Nat) : Int) : Int) = (4478001000043156023912581431993289918637134011480570596404053010241 : Int) * ((1 * 2 ^ 186 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G025082P08AtanP3 * (q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (4478001000043156023912581431993289918637134011480570596404053010241) (((1 * 2 ^ 248 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4478001000043156023912581431993289918637134011480570596404053010241 : Int) * ((1 * 2 ^ 248 : Nat) : Int) = (4478001000043156023912581431993289918637134011480570596404053010241 : Int) * ((1 * 2 ^ 248 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P08AtanP3 * (q11EdgeS001G025082P08AtanDown ^ 2)) = q11EdgeS001G025082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08AtanDown ^ 2) 3 q11EdgeS001G025082P08AtanP3 q11EdgeS001G025082P08AtanP4 q11EdgeS001G025082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4bcd47f58df69e85 : q11EdgeS001G025082P08AtanP5 = N3.frac (205994313979270649102776013425024891376255088696914993165645513142961619467034406801) (((1 * 2 ^ 310 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanP5_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP5 = N3.frac (205994313979270649102776013425024891376255088696914993165645513142961619467034406801) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_4bcd47f58df69e85
  have hBridge2 : q11EdgeS001G025082P08AtanP4 = N3.frac (4478001000043156023912581431993289918637134011480570596404053010241) (((1 * 2 ^ 248 : Nat) : Int)) := root158SharedFracBridge_4948363becfa9b17
  have hBridge3 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge10 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 248 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 248 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4478001000043156023912581431993289918637134011480570596404053010241 : Int) * (46001399726638161 : Int) * (((1 * 2 ^ 310 : Nat) : Int) : Int) = (205994313979270649102776013425024891376255088696914993165645513142961619467034406801 : Int) * ((1 * 2 ^ 248 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G025082P08AtanP4 * (q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (205994313979270649102776013425024891376255088696914993165645513142961619467034406801) (((1 * 2 ^ 310 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (205994313979270649102776013425024891376255088696914993165645513142961619467034406801 : Int) * ((1 * 2 ^ 310 : Nat) : Int) = (205994313979270649102776013425024891376255088696914993165645513142961619467034406801 : Int) * ((1 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P08AtanP4 * (q11EdgeS001G025082P08AtanDown ^ 2)) = q11EdgeS001G025082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08AtanDown ^ 2) 4 q11EdgeS001G025082P08AtanP4 q11EdgeS001G025082P08AtanP5 q11EdgeS001G025082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_93e2cae424ddafae : q11EdgeS001G025082P08AtanP6 = N3.frac (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961) (((1 * 2 ^ 372 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanP6_exact : (q11EdgeS001G025082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P08AtanP6 = N3.frac (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_93e2cae424ddafae
  have hBridge2 : q11EdgeS001G025082P08AtanP5 = N3.frac (205994313979270649102776013425024891376255088696914993165645513142961619467034406801) (((1 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_4bcd47f58df69e85
  have hBridge3 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hInt4 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (214479369 : Int) * (214479369 : Int) * (4611686018427387904 : Int) = (46001399726638161 : Int) * 2147483648 * 2147483648 := rfl
  have hBridge8 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) = N3.frac (46001399726638161) (4611686018427387904) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P08AtanDown ^ 2) = (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanDown) := pow_two q11EdgeS001G025082P08AtanDown
  have hBridge10 : (q11EdgeS001G025082P08AtanDown ^ 2) = N3.frac (46001399726638161) (4611686018427387904) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (4611686018427387904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (205994313979270649102776013425024891376255088696914993165645513142961619467034406801 : Int) * (46001399726638161 : Int) * (((1 * 2 ^ 372 : Nat) : Int) : Int) = (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961 : Int) * ((1 * 2 ^ 310 : Nat) : Int) * 4611686018427387904 := rfl
  have hBridge15 : (q11EdgeS001G025082P08AtanP5 * (q11EdgeS001G025082P08AtanDown ^ 2)) = N3.frac (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961) (((1 * 2 ^ 372 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961 : Int) * ((1 * 2 ^ 372 : Nat) : Int) = (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961 : Int) * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P08AtanP5 * (q11EdgeS001G025082P08AtanDown ^ 2)) = q11EdgeS001G025082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P08AtanDown ^ 2) 5 q11EdgeS001G025082P08AtanP5 q11EdgeS001G025082P08AtanP6 q11EdgeS001G025082P08AtanP5_exact hBridge19
def q11EdgeS001G025082P08AtanSeries : QI := ⟨((791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Rat) / (385 * 2 ^ 403)), ((791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Rat) / (385 * 2 ^ 403))⟩
def q11EdgeS001G025082P08AtanShifted : QI := ⟨((791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Rat) / (385 * 2 ^ 403)), ((791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Rat) / (385 * 2 ^ 403))⟩
def q11EdgeS001G025082P08AtanPositive : QI := ⟨((223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343 : Rat) / (7343292236328125 * 2 ^ 403)), ((223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801 : Rat) / (7343292236328125 * 2 ^ 403))⟩
def q11EdgeS001G025082P08AtanValue : QI := ⟨((404414586939 : Rat) / 274877906944), ((808829173879 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3674dae53e9e6112 : q11EdgeS001G025082P08AtanSeries.lo = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cdd5cbf9d19b81f5 : q11EdgeS001G025082P08AtanSeries.hi = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanSeries_exact : atser q11EdgeS001G025082P08AtanRatio = q11EdgeS001G025082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P08AtanRatio q11EdgeS001G025082P08AtanDown q11EdgeS001G025082P08AtanUp q11EdgeS001G025082P08AtanH0 q11EdgeS001G025082P08AtanP6 q11EdgeS001G025082P08AtanSeries
    q11EdgeS001G025082P08AtanDown_exact q11EdgeS001G025082P08AtanUp_exact q11EdgeS001G025082P08AtanH0_exact q11EdgeS001G025082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08AtanDown = N3.frac (214479369) (2147483648) := rfl
  have hBridge5 : q11EdgeS001G025082P08AtanUp = N3.frac (109813436929) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082P08AtanH0 = N3.frac (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253) (((385 * 2 ^ 310 : Nat) : Int)) := root158SharedFracBridge_409318107b5b2077
  have hBridge7 : q11EdgeS001G025082P08AtanP6 = N3.frac (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961) (((1 * 2 ^ 372 : Nat) : Int)) := root158SharedFracBridge_93e2cae424ddafae
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (2147483648 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2147483647 rfl
  have hInt10 : (0 : Int) * 2147483648 ≤ (214479369 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 214479369 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 310 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 310 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (214479369 : Int) * (800426696850777360687521059504201122113733945519493081550505936687092531146255144837937921982253 : Int) * (((385 * 2 ^ 341 : Nat) : Int) : Int) = (171675012871309015479744923016672509520045602868901253330818054931401556524861650177844532767924852638357 : Int) * 2147483648 * ((385 * 2 ^ 310 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanH0) = N3.frac (171675012871309015479744923016672509520045602868901253330818054931401556524861650177844532767924852638357) (((385 * 2 ^ 341 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 372 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 372 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (214479369 : Int) * (9476026778775036344719607986511389003202167909793933387313329349861345546892178357088796080604532961 : Int) * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (2032412244138772388167528002874323224720339952724651752938995484247441630388394325063861660337733368014981609 : Int) * 2147483648 * ((1 * 2 ^ 372 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) = N3.frac (2032412244138772388167528002874323224720339952724651752938995484247441630388394325063861660337733368014981609) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2032412244138772388167528002874323224720339952724651752938995484247441630388394325063861660337733368014981609 : Int) * 1 * (((1 * 2 ^ 403 : Nat) : Int) : Int) = (156339403395290183705194461759563324978487688671127057918384268019033971568338025004912435410594874462690893 : Int) * ((1 * 2 ^ 403 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) / (13 : Rat)) = N3.frac (156339403395290183705194461759563324978487688671127057918384268019033971568338025004912435410594874462690893) (((1 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((171675012871309015479744923016672509520045602868901253330818054931401556524861650177844532767924852638357 : Int) * ((1 * 2 ^ 403 : Nat) : Int) - (156339403395290183705194461759563324978487688671127057918384268019033971568338025004912435410594874462690893 : Int) * ((385 * 2 ^ 341 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * ((385 * 2 ^ 341 : Nat) : Int) * ((1 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanH0) - ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) / (13 : Rat))) = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 341 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 341 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((171675012871309015479744923016672509520045602868901253330818054931401556524861650177844532767924852638357 : Int) * ((1 * 2 ^ 403 : Nat) : Int) + (156339403395290183705194461759563324978487688671127057918384268019033971568338025004912435410594874462690893 : Int) * ((385 * 2 ^ 341 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (791711256572017834635834192265393230009080650251201650963104029790430432414817044614124799842698975172197187617710404227533 : Int) * ((385 * 2 ^ 341 : Nat) : Int) * ((1 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanH0) + ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) / (13 : Rat))) = N3.frac (791711256572017834635834192265393230009080650251201650963104029790430432414817044614124799842698975172197187617710404227533) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2147483648 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((109813436929 : Int) * 2147483648 - (214479369 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 2147483648 := rfl
  have hBridge43 : (q11EdgeS001G025082P08AtanUp - q11EdgeS001G025082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((791711256572017834635834192265393230009080650251201650963104029790430432414817044614124799842698975172197187617710404227533 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 403 : Nat) : Int)) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * ((385 * 2 ^ 403 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanH0) + ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P08AtanUp - q11EdgeS001G025082P08AtanDown)) = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P08AtanSeries.lo = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_3674dae53e9e6112
  have hBridge52 : q11EdgeS001G025082P08AtanSeries.hi = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_cdd5cbf9d19b81f5
  have hInt53 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanH0) - ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) / (13 : Rat))) = q11EdgeS001G025082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanH0) + ((q11EdgeS001G025082P08AtanDown * q11EdgeS001G025082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P08AtanUp - q11EdgeS001G025082P08AtanDown)) = q11EdgeS001G025082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_63c8900c53f68625 : q11EdgeS001G025082P08AtanShifted.lo = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b35eca2979c33128 : q11EdgeS001G025082P08AtanShifted.hi = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanShifted_exact : atanS q11EdgeS001G025082P08AtanReduced = q11EdgeS001G025082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P08AtanReduced q11EdgeS001G025082P08AtanRatio q11EdgeS001G025082P08AtanIndex q11EdgeS001G025082P08AtanSeries q11EdgeS001G025082P08AtanShifted
    q11EdgeS001G025082P08AtanIndex_exact q11EdgeS001G025082P08AtanRatio_exact q11EdgeS001G025082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08AtanSeries.lo = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_3674dae53e9e6112
  have hBridge5 : q11EdgeS001G025082P08AtanSeries.hi = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_cdd5cbf9d19b81f5
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt8 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt9 : ((0 : Int) * ((385 * 2 ^ 403 : Nat) : Int) + (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * 1) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * 1 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P08AtanSeries.lo) = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt13 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : ((0 : Int) * ((385 * 2 ^ 403 : Nat) : Int) + (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * 1) * (((385 * 2 ^ 403 : Nat) : Int) : Int) = (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * 1 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P08AtanSeries.hi) = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P08AtanShifted.lo = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_63c8900c53f68625
  have hBridge17 : q11EdgeS001G025082P08AtanShifted.hi = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_b35eca2979c33128
  have hInt18 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt19 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt20 : (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P08AtanSeries.lo) = q11EdgeS001G025082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt24 : (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * ((385 * 2 ^ 403 : Nat) : Int) = (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P08AtanSeries.hi) = q11EdgeS001G025082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_c468af9055830273 : q11EdgeS001G025082P08AtanPositive.lo = N3.frac (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c2f741a55dac0c0f : q11EdgeS001G025082P08AtanPositive.hi = N3.frac (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := by simp only [q11EdgeS001G025082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P08AtanPositive_exact : atanP q11EdgeS001G025082P08AtanMagnitude = q11EdgeS001G025082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P08AtanMagnitude q11EdgeS001G025082P08AtanReduced q11EdgeS001G025082P08AtanShifted q11EdgeS001G025082P08AtanPositive
    q11EdgeS001G025082P08AtanReduced_exact q11EdgeS001G025082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08AtanMagnitude = N3.frac (1441075199451429625079) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (1441075199451429625079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1297148189926429625078 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P08AtanShifted.lo = N3.frac (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_63c8900c53f68625
  have hBridge24 : q11EdgeS001G025082P08AtanShifted.hi = N3.frac (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613) (((385 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_b35eca2979c33128
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt33 : ((157079632679489661923 : Int) * ((385 * 2 ^ 403 : Nat) : Int) - (791711256579251345790777598607292830247191808295518753213741654992208888607136248411477793848567168087222275223048763953613 : Int) * 100000000000000000000) * (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) = (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343 : Int) * 100000000000000000000 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P08AtanShifted.hi) = N3.frac (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((385 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt42 : (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt43 : ((314159265358979323847 : Int) * ((385 * 2 ^ 403 : Nat) : Int) - (791711256571897453295219818823940230273525786490968215442827261955833276528442388456017179563445192596931029564374132239923 : Int) * 200000000000000000000) * (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) = (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801 : Int) * 200000000000000000000 * ((385 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P08AtanShifted.lo) = N3.frac (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P08AtanPositive.lo = N3.frac (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_c468af9055830273
  have hBridge46 : q11EdgeS001G025082P08AtanPositive.hi = N3.frac (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_c2f741a55dac0c0f
  have hInt47 : (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt48 : (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt49 : (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343 : Int) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) = (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343 : Int) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P08AtanShifted.hi) = q11EdgeS001G025082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt52 : (((7343292236328125 * 2 ^ 403 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt53 : (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801 : Int) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) = (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801 : Int) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P08AtanShifted.lo) = q11EdgeS001G025082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P08AtanValue_exact : atanI q11EdgeS001G025082P08AtanArgument = q11EdgeS001G025082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P08AtanArgument q11EdgeS001G025082P08AtanMagnitude q11EdgeS001G025082P08AtanPositive q11EdgeS001G025082P08AtanValue
    q11EdgeS001G025082P08AtanMagnitude_exact q11EdgeS001G025082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08AtanArgument = N3.frac (1441075199451429625079) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (1441075199451429625079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1441075199451429625079 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P08AtanPositive.lo = N3.frac (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_c468af9055830273
  have hBridge10 : q11EdgeS001G025082P08AtanPositive.hi = N3.frac (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801) (((7343292236328125 * 2 ^ 403 : Nat) : Int)) := root158SharedFracBridge_c2f741a55dac0c0f
  have hInt11 : 0 < ((7343292236328125 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt12 : (1617658347756 : Int) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) ≤ (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 127891612846398164243795939691235551797057065011788574409528225943979629637919309350998022702006446415046658815180332660598666933376647168 rfl
  have hInt13 : (223185533588150870552951973593200406159409041842039013898979292459266533751128574052861091741760140058000224507036267515982976130781570343 : Int) * 1099511627776 < ((1617658347756 : Int)+1) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 23806111009720580723478364694317361352499931179503395262072703662366399182344951502946902379300478802058858947500908939401333066623352831 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P08AtanPositive.lo) = N3.frac (1617658347756) 1099511627776 := root129_rdn_cert (1617658347756 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((7343292236328125 * 2 ^ 403) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 7343292236328125 403 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 7343292236328124)
  have hInt16 : ((1617658347758 : Int)-1) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) < (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 130416193372686365593472697187988979566354657868224055666021501808699270107537995428185140984844487189760086003389150032583335022560280575 rfl
  have hInt17 : (223185533588291134921682984562474755224319304465890731287811229529082086542271724650360683333865649432382010550187908490367339473989507801 : Int) * 1099511627776 ≤ (1617658347758 : Int) * ((7343292236328125 * 2 ^ 403 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 21281530483432379373801607197563933583202338323067914005579427797646758712726265425759784096462438027345431759292091567416664977439719424 rfl
  have hBridge18 : (rup q11EdgeS001G025082P08AtanPositive.hi) = N3.frac (1617658347758) 1099511627776 := root129_rup_cert (1617658347758 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P08AtanValue.lo = N3.frac (404414586939) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G025082P08AtanValue.hi = N3.frac (808829173879) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1617658347756 : Int) * 274877906944 = (404414586939 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P08AtanPositive.lo) = q11EdgeS001G025082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1617658347758 : Int) * 549755813888 = (808829173879 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P08AtanPositive.hi) = q11EdgeS001G025082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P08 : EV := ⟨⟨((-447830143743 : Rat) / 549755813888), ((-895660285437 : Rat) / 1099511627776)⟩, ⟨((318163071959 : Rat) / 2199023255552), ((318163075521 : Rat) / 2199023255552)⟩, ⟨((404414586939 : Rat) / 274877906944), ((808829173879 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G025082P08AtU_exact : edge q11EdgeS001G025082P08U q11EdgeS001G025082Y = q11EdgeS001G025082P08 := by
  refine q11Edge082_exact q11EdgeS001G025082P08U q11EdgeS001G025082Y q11EdgeS001G025082P08LogArgument q11EdgeS001G025082P08AtanArgument q11EdgeS001G025082P08LogValue q11EdgeS001G025082P08AtanValue q11EdgeS001G025082P08
    q11EdgeS001G025082P08LogArgument_exact q11EdgeS001G025082P08AtanArgument_exact q11EdgeS001G025082P08LogValue_exact q11EdgeS001G025082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P08U = N3.frac (1441075199451429625079) (1253160120374639605000) := rfl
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
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (1441075199451429625079 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1441075199451429625079 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P08LogValue.lo = N3.frac (318163071959) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G025082P08LogValue.hi = N3.frac (318163075521) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (318163071959 : Int) * (2199023255552 : Int) = (318163071959 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) = N3.frac (318163071959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (318163075521 : Int) * (2199023255552 : Int) = (318163075521 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) = N3.frac (318163075521) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P08AtanValue.lo = N3.frac (404414586939) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G025082P08AtanValue.hi = N3.frac (808829173879) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((318163071959 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880860183593 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1880860183593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1441075199451429625079 : Int) * (-1880860183593 : Int) * (2755728247634176190085815336960000 : Int) = (-2710460964211535017512407097128847 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) - (1 : Rat))) = N3.frac (-2710460964211535017512407097128847) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (404414586939 : Int) * (1076456346732100074252271616 : Int) = (181894319082557479981171875 : Int) * 250632024074927921 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.lo) = N3.frac (181894319082557479981171875) (1076456346732100074252271616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076456346732100074252271616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2710460964211535017512407097128847 : Int) * 1076456346732100074252271616 + (181894319082557479981171875 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (-2244811507360187868760607097128847 : Int) * 2755728247634176190085815336960000 * 1076456346732100074252271616 := rfl
  have hBridge57 : ((q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.lo)) = N3.frac (-2244811507360187868760607097128847) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((318163075521 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1880860180031 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1880860180031) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1441075199451429625079 : Int) * (-1880860180031 : Int) * (2755728247634176190085815336960000 : Int) = (-2710460959078425157066414772597449 : Int) * 1253160120374639605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2710460959078425157066414772597449) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (808829173879 : Int) * (2152912693464200148504543232 : Int) = (363788638165564731867109375 : Int) * 250632024074927921 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.hi) = N3.frac (363788638165564731867109375) (2152912693464200148504543232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2152912693464200148504543232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2755728247634176190085815336960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2710460959078425157066414772597449 : Int) * 2152912693464200148504543232 + (363788638165564731867109375 : Int) * 2755728247634176190085815336960000) * (2755728247634176190085815336960000 : Int) = (-2244811502226502300276514772597449 : Int) * 2755728247634176190085815336960000 * 2152912693464200148504543232 := rfl
  have hBridge77 : ((q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.hi)) = N3.frac (-2244811502226502300276514772597449) (2755728247634176190085815336960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-895660287486 : Int) * 2755728247634176190085815336960000 ≤ (-2244811507360187868760607097128847 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1420877452894178682184860306505728 rfl
  have hInt80 : (-2244811507360187868760607097128847 : Int) * 1099511627776 < ((-895660287486 : Int)+1) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1334850794739997507900955030454271 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.lo))) = N3.frac (-895660287486) 1099511627776 := root129_rdn_cert (-895660287486 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2755728247634176190085815336960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-895660285437 : Int)-1) * 2755728247634176190085815336960000 < (-2244811502226502300276514772597449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2236402192205617893820121613336575 rfl
  have hInt84 : (-2244811502226502300276514772597449 : Int) * 1099511627776 ≤ (-895660285437 : Int) * 2755728247634176190085815336960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 519326055428558296265693723623424 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.hi))) = N3.frac (-895660285437) 1099511627776 := root129_rup_cert (-895660285437 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P08.g.lo = N3.frac (-447830143743) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-895660287486 : Int) * 549755813888 = (-447830143743 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.lo))) = q11EdgeS001G025082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P08.g.hi = N3.frac (-895660285437) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-895660285437 : Int) * 1099511627776 = (-895660285437 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P08AtanValue.hi))) = q11EdgeS001G025082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P08.l.lo = N3.frac (318163071959) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (318163071959 : Int) * 2199023255552 = (318163071959 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.lo) = q11EdgeS001G025082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P08.l.hi = N3.frac (318163075521) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (318163075521 : Int) * 2199023255552 = (318163075521 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P08LogValue.hi) = q11EdgeS001G025082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P08.a.lo = N3.frac (404414586939) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404414586939 : Int) * 274877906944 = (404414586939 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G025082P08AtanValue.lo = q11EdgeS001G025082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P08.a.hi = N3.frac (808829173879) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (808829173879 : Int) * 549755813888 = (808829173879 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G025082P08AtanValue.hi = q11EdgeS001G025082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P08_exact : edge (q11EdgeS001G025082X - pinnedEdge 8) q11EdgeS001G025082Y = q11EdgeS001G025082P08 := by
  rw [q11EdgeS001G025082P08U_exact]
  exact q11EdgeS001G025082P08AtU_exact

end Li2Lean.P0.Q11Data
end
