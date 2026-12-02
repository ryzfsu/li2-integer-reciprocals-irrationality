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
def q11EdgeS001G025082F04U : Rat := ((8646745891605607353829 : Rat) / 1253160120374639605000)
def q11EdgeS001G025082F04LogArgument : Rat := ((74786929498069259118652963000289763600961241 : Rat) / 1570410287297381224857460033634556025000000)
def q11EdgeS001G025082F04AtanArgument : Rat := ((8646745891605607353829 : Rat) / 143927009525000000000)
theorem q11EdgeS001G025082F04U_exact : q11EdgeS001G025082X + frequencyEdge 4 = q11EdgeS001G025082F04U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 2 + (9 : Int) * 1253160120374639605000) * (1253160120374639605000 : Int) = (8646745891605607353829 : Int) * 1253160120374639605000 * 2 := rfl
  have hBridge7 : (q11EdgeS001G025082X + frequencyEdge 4) = N3.frac (8646745891605607353829) (1253160120374639605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082F04U = N3.frac (8646745891605607353829) (1253160120374639605000) := rfl
  have hInt9 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (8646745891605607353829 : Int) * 1253160120374639605000 = (8646745891605607353829 : Int) * 1253160120374639605000 := rfl
  have hBridge12 : (q11EdgeS001G025082X + frequencyEdge 4) = q11EdgeS001G025082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082F04LogArgument_exact : q11EdgeS001G025082F04U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082F04LogArgument := by
  have hBridge1 : q11EdgeS001G025082F04U = N3.frac (8646745891605607353829) (1253160120374639605000) := rfl
  have hInt2 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (8646745891605607353829 : Int) * (8646745891605607353829 : Int) * (1570410287297381224857460033634556025000000 : Int) = (74766214513998449677927338000289763600961241 : Int) * 1253160120374639605000 * 1253160120374639605000 := rfl
  have hBridge6 : (q11EdgeS001G025082F04U * q11EdgeS001G025082F04U) = N3.frac (74766214513998449677927338000289763600961241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04U ^ 2) = (q11EdgeS001G025082F04U * q11EdgeS001G025082F04U) := pow_two q11EdgeS001G025082F04U
  have hBridge8 : (q11EdgeS001G025082F04U ^ 2) = N3.frac (74766214513998449677927338000289763600961241) (1570410287297381224857460033634556025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((74766214513998449677927338000289763600961241 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 1570410287297381224857460033634556025000000) * (1570410287297381224857460033634556025000000 : Int) = (74786929498069259118652963000289763600961241 : Int) * 1570410287297381224857460033634556025000000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082F04U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (74786929498069259118652963000289763600961241) (1570410287297381224857460033634556025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082F04LogArgument = N3.frac (74786929498069259118652963000289763600961241) (1570410287297381224857460033634556025000000) := rfl
  have hInt23 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (74786929498069259118652963000289763600961241 : Int) * 1570410287297381224857460033634556025000000 = (74786929498069259118652963000289763600961241 : Int) * 1570410287297381224857460033634556025000000 := rfl
  have hBridge26 : ((q11EdgeS001G025082F04U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082F04AtanArgument_exact : q11EdgeS001G025082F04U / q11EdgeS001G025082Y = q11EdgeS001G025082F04AtanArgument := by
  have hBridge1 : q11EdgeS001G025082F04U = N3.frac (8646745891605607353829) (1253160120374639605000) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8646745891605607353829 : Int) * 250632024074927921 * (143927009525000000000 : Int) = (8646745891605607353829 : Int) * 1253160120374639605000 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082F04U / q11EdgeS001G025082Y) = N3.frac (8646745891605607353829) (143927009525000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082F04AtanArgument = N3.frac (8646745891605607353829) (143927009525000000000) := rfl
  have hInt10 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (8646745891605607353829 : Int) * 143927009525000000000 = (8646745891605607353829 : Int) * 143927009525000000000 := rfl
  have hBridge13 : (q11EdgeS001G025082F04U / q11EdgeS001G025082Y) = q11EdgeS001G025082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082F04LogK : Int := 6
def q11EdgeS001G025082F04LogDown : Rat := ((818149037765 : Rat) / 1099511627776)
def q11EdgeS001G025082F04LogUp : Rat := ((409074518883 : Rat) / 549755813888)
def q11EdgeS001G025082F04LogY : Rat := ((-281362590011 : Rat) / 1917660665541)
theorem q11EdgeS001G025082F04LogK_exact : logRed q11EdgeS001G025082F04LogArgument = q11EdgeS001G025082F04LogK := by
  have hBridge1 : q11EdgeS001G025082F04LogArgument = N3.frac (74786929498069259118652963000289763600961241) (1570410287297381224857460033634556025000000) := rfl
  have hInt2 : (1570410287297381224857460033634556025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (566955743700771035005784545187878309112361 : Int) * 74786929498069259118652963000289763600961241 + (-26999873584402807965569422260628563124019243 : Int) * 1570410287297381224857460033634556025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082F04LogArgument.num = (74786929498069259118652963000289763600961241 : Int) ∧ q11EdgeS001G025082F04LogArgument.den = (1570410287297381224857460033634556025000000 : Nat) := N3.canonical hInt2 (566955743700771035005784545187878309112361) (-26999873584402807965569422260628563124019243) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 74786929498069259118652963000289763600961241 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (74786929498069259118652963000289763600961241 : Nat) < 2 ^ (145 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 74786929498069259118652963000289763600961241 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1570410287297381224857460033634556025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1570410287297381224857460033634556025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1570410287297381224857460033634556025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (50253129193516199195438721076305792800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (74786929498069259118652963000289763600961241 : Int) * 1 * (50253129193516199195438721076305792800000000 : Int) = (74786929498069259118652963000289763600961241 : Int) * 1570410287297381224857460033634556025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082F04LogArgument / pow2z (5 : Int)) = N3.frac (74786929498069259118652963000289763600961241) (50253129193516199195438721076305792800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (50253129193516199195438721076305792800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50253129193516199195438721076305792799999999 rfl
  have hInt41 : (4 : Int) * 50253129193516199195438721076305792800000000 < (74786929498069259118652963000289763600961241 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23348271720142980574204004695646119602883722 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G025082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (145 : Int) - 140 = 5 := rfl
  have he : (Nat.log2 q11EdgeS001G025082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 74786929498069259118652963000289763600961241 : Int) - (Nat.log2 1570410287297381224857460033634556025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G025082F04LogArgument (5) he hBridge42
theorem q11EdgeS001G025082F04LogDown_exact : rdn (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK) = q11EdgeS001G025082F04LogDown := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogArgument = N3.frac (74786929498069259118652963000289763600961241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100506258387032398390877442152611585600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74786929498069259118652963000289763600961241 : Int) * 1 * (100506258387032398390877442152611585600000000 : Int) = (74786929498069259118652963000289763600961241 : Int) * 1570410287297381224857460033634556025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK) = N3.frac (74786929498069259118652963000289763600961241) (100506258387032398390877442152611585600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100506258387032398390877442152611585600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (818149037765 : Int) * 100506258387032398390877442152611585600000000 ≤ (74786929498069259118652963000289763600961241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 80064045359936821690479696132199226195030016 rfl
  have hInt18 : (74786929498069259118652963000289763600961241 : Int) * 1099511627776 < ((818149037765 : Int)+1) * 100506258387032398390877442152611585600000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20442213027095576700397746020412359404969983 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK)) = N3.frac (818149037765) 1099511627776 := root129_rdn_cert (818149037765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F04LogDown = N3.frac (818149037765) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818149037765 : Int) * 1099511627776 = (818149037765 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK)) = q11EdgeS001G025082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F04LogUp_exact : rup (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK) = q11EdgeS001G025082F04LogUp := by
  have hBridge1 : (64 : Rat) = N3.frac (64) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (64 : Int)
  have hInt2 : 0 ≤ (6 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hInt3 : ((2 : Int) ^ 6) = 64 := rfl
  have hBridge4 : pow2z (6 : Int) = (64 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (6 : Int) = (64 : Rat) := hBridge4
  have hBridge6 : pow2z (6 : Int) = N3.frac (64) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082F04LogK = pow2z (6 : Int) := by simp only [q11EdgeS001G025082F04LogK]
  have hBridge8 : pow2z q11EdgeS001G025082F04LogK = N3.frac (64) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogArgument = N3.frac (74786929498069259118652963000289763600961241) (1570410287297381224857460033634556025000000) := rfl
  have hInt10 : (1570410287297381224857460033634556025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100506258387032398390877442152611585600000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (64 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (74786929498069259118652963000289763600961241 : Int) * 1 * (100506258387032398390877442152611585600000000 : Int) = (74786929498069259118652963000289763600961241 : Int) * 1570410287297381224857460033634556025000000 * (64 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK) = N3.frac (74786929498069259118652963000289763600961241) (100506258387032398390877442152611585600000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (100506258387032398390877442152611585600000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((818149037766 : Int)-1) * 100506258387032398390877442152611585600000000 < (74786929498069259118652963000289763600961241 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80064045359936821690479696132199226195030015 rfl
  have hInt18 : (74786929498069259118652963000289763600961241 : Int) * 1099511627776 ≤ (818149037766 : Int) * 100506258387032398390877442152611585600000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20442213027095576700397746020412359404969984 rfl
  have hBridge19 : (rup (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK)) = N3.frac (818149037766) 1099511627776 := root129_rup_cert (818149037766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082F04LogUp = N3.frac (409074518883) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (818149037766 : Int) * 549755813888 = (409074518883 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082F04LogArgument / pow2z q11EdgeS001G025082F04LogK)) = q11EdgeS001G025082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082F04LogY_exact : logCoordinate q11EdgeS001G025082F04LogDown = q11EdgeS001G025082F04LogY := by
  have hBridge1 : q11EdgeS001G025082F04LogDown = N3.frac (818149037765) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((818149037765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-281362590011 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082F04LogDown - (1 : Rat)) = N3.frac (-281362590011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((818149037765 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1917660665541 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082F04LogDown + (1 : Rat)) = N3.frac (1917660665541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-281362590011 : Int) * 1099511627776 * (1917660665541 : Int) = (-281362590011 : Int) * 1099511627776 * (1917660665541 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082F04LogDown - (1 : Rat)) / (q11EdgeS001G025082F04LogDown + (1 : Rat))) = N3.frac (-281362590011) (1917660665541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082F04LogDown = ((q11EdgeS001G025082F04LogDown - (1 : Rat)) / (q11EdgeS001G025082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082F04LogDown = N3.frac (-281362590011) (1917660665541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt23 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-281362590011 : Int) * 1917660665541 = (-281362590011 : Int) * 1917660665541 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082F04LogDown = q11EdgeS001G025082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082F04LogH0 : Rat := ((86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124 : Rat) / 86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795)
def q11EdgeS001G025082F04LogH1 : Rat := ((7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449 : Rat) / 23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195)
def q11EdgeS001G025082F04LogH2 : Rat := ((1296400647627259023727338242596943566462438665924377091136121305695789423904 : Rat) / 6382194511608592605803577688167449838157673412890713142151491650942554062595)
def q11EdgeS001G025082F04LogH3 : Rat := ((50430793257905813263461855130351962949583990441837 : Rat) / 347101516689039059483141661823247240212810615379199)
def q11EdgeS001G025082F04LogH4 : Rat := ((1524597439752368311328540 : Rat) / 13483882236598220571016497)
def q11EdgeS001G025082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F04LogP1 : Rat := ((79164907057698076980121 : Rat) / 3677422428163151064822681)
def q11EdgeS001G025082F04LogP2 : Rat := ((6267082509453974799749307714697968855029174641 : Rat) / 13523435715157365953888636174931710657641972027761)
def q11EdgeS001G025082F04LogP3 : Rat := ((496133004383849144873742901295006809672402043422117619813740394311561 : Rat) / 49731385804742280045222683284421687050579273347200362146634999877474447241)
def q11EdgeS001G025082F04LogP4 : Rat := ((39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881 : Rat) / 182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121)
def q11EdgeS001G025082F04LogP5 : Rat := ((3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601 : Rat) / 672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401)
def q11EdgeS001G025082F04LogP6 : Rat := ((246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721 : Rat) / 2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081)
theorem q11EdgeS001G025082F04LogH6_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 6 0 = q11EdgeS001G025082F04LogH6 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082F04LogH5_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 5 1 = q11EdgeS001G025082F04LogH5 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F04LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79164907057698076980121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3677422428163151064822681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH6)) = q11EdgeS001G025082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 5 0 q11EdgeS001G025082F04LogH6 q11EdgeS001G025082F04LogH5 q11EdgeS001G025082F04LogH6_exact hBridge32
theorem q11EdgeS001G025082F04LogH4_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 4 2 = q11EdgeS001G025082F04LogH4 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH4 = N3.frac (1524597439752368311328540) (13483882236598220571016497) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F04LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40451646709794661713049491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79164907057698076980121 : Int) * (1 : Int) * (40451646709794661713049491 : Int) = (79164907057698076980121 : Int) * 3677422428163151064822681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH5) = N3.frac (79164907057698076980121) (40451646709794661713049491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40451646709794661713049491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (13483882236598220571016497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 40451646709794661713049491 + (79164907057698076980121 : Int) * 9) * (13483882236598220571016497 : Int) = (1524597439752368311328540 : Int) * 9 * 40451646709794661713049491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH5)) = N3.frac (1524597439752368311328540) (13483882236598220571016497) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (13483882236598220571016497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (13483882236598220571016497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1524597439752368311328540 : Int) * 13483882236598220571016497 = (1524597439752368311328540 : Int) * 13483882236598220571016497 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH5)) = q11EdgeS001G025082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 4 1 q11EdgeS001G025082F04LogH5 q11EdgeS001G025082F04LogH4 q11EdgeS001G025082F04LogH5_exact hBridge32
theorem q11EdgeS001G025082F04LogH3_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 3 3 = q11EdgeS001G025082F04LogH3 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH3 = N3.frac (50430793257905813263461855130351962949583990441837) (347101516689039059483141661823247240212810615379199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F04LogH4 = N3.frac (1524597439752368311328540) (13483882236598220571016497) := rfl
  have hInt19 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (13483882236598220571016497 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (49585930955577008497591665974749605744687230768457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79164907057698076980121 : Int) * (1524597439752368311328540 : Int) * (49585930955577008497591665974749605744687230768457 : Int) = (120694614618400680838598450800336743556679953340 : Int) * 3677422428163151064822681 * 13483882236598220571016497 := rfl
  have hBridge23 : ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH4) = N3.frac (120694614618400680838598450800336743556679953340) (49585930955577008497591665974749605744687230768457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (49585930955577008497591665974749605744687230768457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (347101516689039059483141661823247240212810615379199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 49585930955577008497591665974749605744687230768457 + (120694614618400680838598450800336743556679953340 : Int) * 7) * (347101516689039059483141661823247240212810615379199 : Int) = (50430793257905813263461855130351962949583990441837 : Int) * 7 * 49585930955577008497591665974749605744687230768457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH4)) = N3.frac (50430793257905813263461855130351962949583990441837) (347101516689039059483141661823247240212810615379199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (347101516689039059483141661823247240212810615379199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (347101516689039059483141661823247240212810615379199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (50430793257905813263461855130351962949583990441837 : Int) * 347101516689039059483141661823247240212810615379199 = (50430793257905813263461855130351962949583990441837 : Int) * 347101516689039059483141661823247240212810615379199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH4)) = q11EdgeS001G025082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 3 2 q11EdgeS001G025082F04LogH4 q11EdgeS001G025082F04LogH3 q11EdgeS001G025082F04LogH4_exact hBridge32
theorem q11EdgeS001G025082F04LogH2_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 2 4 = q11EdgeS001G025082F04LogH2 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH2 = N3.frac (1296400647627259023727338242596943566462438665924377091136121305695789423904) (6382194511608592605803577688167449838157673412890713142151491650942554062595) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F04LogH3 = N3.frac (50430793257905813263461855130351962949583990441837) (347101516689039059483141661823247240212810615379199) := rfl
  have hInt19 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (347101516689039059483141661823247240212810615379199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1276438902321718521160715537633489967631534682578142628430298330188510812519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79164907057698076980121 : Int) * (50430793257905813263461855130351962949583990441837 : Int) * (1276438902321718521160715537633489967631534682578142628430298330188510812519 : Int) = (3992349061108100513324540992690719766180796669246892541164595101455722277 : Int) * 3677422428163151064822681 * 347101516689039059483141661823247240212810615379199 := rfl
  have hBridge23 : ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH3) = N3.frac (3992349061108100513324540992690719766180796669246892541164595101455722277) (1276438902321718521160715537633489967631534682578142628430298330188510812519) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1276438902321718521160715537633489967631534682578142628430298330188510812519 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (6382194511608592605803577688167449838157673412890713142151491650942554062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1276438902321718521160715537633489967631534682578142628430298330188510812519 + (3992349061108100513324540992690719766180796669246892541164595101455722277 : Int) * 5) * (6382194511608592605803577688167449838157673412890713142151491650942554062595 : Int) = (1296400647627259023727338242596943566462438665924377091136121305695789423904 : Int) * 5 * 1276438902321718521160715537633489967631534682578142628430298330188510812519 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH3)) = N3.frac (1296400647627259023727338242596943566462438665924377091136121305695789423904) (6382194511608592605803577688167449838157673412890713142151491650942554062595) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6382194511608592605803577688167449838157673412890713142151491650942554062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6382194511608592605803577688167449838157673412890713142151491650942554062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1296400647627259023727338242596943566462438665924377091136121305695789423904 : Int) * 6382194511608592605803577688167449838157673412890713142151491650942554062595 = (1296400647627259023727338242596943566462438665924377091136121305695789423904 : Int) * 6382194511608592605803577688167449838157673412890713142151491650942554062595 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH3)) = q11EdgeS001G025082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 2 3 q11EdgeS001G025082F04LogH3 q11EdgeS001G025082F04LogH2 q11EdgeS001G025082F04LogH3_exact hBridge32
theorem q11EdgeS001G025082F04LogH1_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 1 5 = q11EdgeS001G025082F04LogH1 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH1 = N3.frac (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449) (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F04LogH2 = N3.frac (1296400647627259023727338242596943566462438665924377091136121305695789423904) (6382194511608592605803577688167449838157673412890713142151491650942554062595) := rfl
  have hInt19 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6382194511608592605803577688167449838157673412890713142151491650942554062595 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79164907057698076980121 : Int) * (1296400647627259023727338242596943566462438665924377091136121305695789423904 : Int) * (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) = (102629436778951555642161835308512982716974648918927144049296734847622992417624978248272034650212384 : Int) * 3677422428163151064822681 * 6382194511608592605803577688167449838157673412890713142151491650942554062595 := rfl
  have hBridge23 : ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH2) = N3.frac (102629436778951555642161835308512982716974648918927144049296734847622992417624978248272034650212384) (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 + (102629436778951555642161835308512982716974648918927144049296734847622992417624978248272034650212384 : Int) * 3) * (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) = (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449 : Int) * 3 * 23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH2)) = N3.frac (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449) (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449 : Int) * 23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 = (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449 : Int) * 23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH2)) = q11EdgeS001G025082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 1 4 q11EdgeS001G025082F04LogH2 q11EdgeS001G025082F04LogH1 q11EdgeS001G025082F04LogH2_exact hBridge32
theorem q11EdgeS001G025082F04LogH0_exact : hsum (q11EdgeS001G025082F04LogY ^ 2) 0 6 = q11EdgeS001G025082F04LogH0 := by
  have hBridge1 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt2 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge6 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge8 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082F04LogH0 = N3.frac (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124) (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082F04LogH1 = N3.frac (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449) (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195) := rfl
  have hInt19 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (79164907057698076980121 : Int) * (7925971182742020434499312485738988016974398367653910757131053953741636172392989805494594757933451449 : Int) * (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) = (627458772023765348133307449521051976669710367757734454530715060125422687788458145838213697601131103232713836387204491645329 : Int) * 3677422428163151064822681 * 23470025237889206636571451951291425102772271156204950839245271656682039539926094481738968169849717195 := rfl
  have hBridge23 : ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH1) = N3.frac (627458772023765348133307449521051976669710367757734454530715060125422687788458145838213697601131103232713836387204491645329) (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 + (627458772023765348133307449521051976669710367757734454530715060125422687788458145838213697601131103232713836387204491645329 : Int) * 1) * (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) = (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124 : Int) * 1 * 86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH1)) = N3.frac (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124) (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124 : Int) * 86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 = (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124 : Int) * 86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082F04LogY ^ 2) * q11EdgeS001G025082F04LogH1)) = q11EdgeS001G025082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 0 5 q11EdgeS001G025082F04LogH1 q11EdgeS001G025082F04LogH0 q11EdgeS001G025082F04LogH1_exact hBridge32
theorem q11EdgeS001G025082F04LogP0_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F04LogP0 := by
  have hBridge1 : q11EdgeS001G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082F04LogP1_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F04LogP1 := by
  have hBridge1 : q11EdgeS001G025082F04LogP1 = N3.frac (79164907057698076980121) (3677422428163151064822681) := rfl
  have hBridge2 : q11EdgeS001G025082F04LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt4 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge8 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge10 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (79164907057698076980121 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1 * 3677422428163151064822681 := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogP0 * (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (79164907057698076980121 : Int) * 3677422428163151064822681 = (79164907057698076980121 : Int) * 3677422428163151064822681 := rfl
  have hBridge19 : (q11EdgeS001G025082F04LogP0 * (q11EdgeS001G025082F04LogY ^ 2)) = q11EdgeS001G025082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 0 q11EdgeS001G025082F04LogP0 q11EdgeS001G025082F04LogP1 q11EdgeS001G025082F04LogP0_exact hBridge19
theorem q11EdgeS001G025082F04LogP2_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F04LogP2 := by
  have hBridge1 : q11EdgeS001G025082F04LogP2 = N3.frac (6267082509453974799749307714697968855029174641) (13523435715157365953888636174931710657641972027761) := rfl
  have hBridge2 : q11EdgeS001G025082F04LogP1 = N3.frac (79164907057698076980121) (3677422428163151064822681) := rfl
  have hBridge3 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt4 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge8 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge10 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge9.trans hBridge8
  have hInt11 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13523435715157365953888636174931710657641972027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (79164907057698076980121 : Int) * (79164907057698076980121 : Int) * (13523435715157365953888636174931710657641972027761 : Int) = (6267082509453974799749307714697968855029174641 : Int) * 3677422428163151064822681 * 3677422428163151064822681 := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogP1 * (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (6267082509453974799749307714697968855029174641) (13523435715157365953888636174931710657641972027761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13523435715157365953888636174931710657641972027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13523435715157365953888636174931710657641972027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6267082509453974799749307714697968855029174641 : Int) * 13523435715157365953888636174931710657641972027761 = (6267082509453974799749307714697968855029174641 : Int) * 13523435715157365953888636174931710657641972027761 := rfl
  have hBridge19 : (q11EdgeS001G025082F04LogP1 * (q11EdgeS001G025082F04LogY ^ 2)) = q11EdgeS001G025082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 1 q11EdgeS001G025082F04LogP1 q11EdgeS001G025082F04LogP2 q11EdgeS001G025082F04LogP1_exact hBridge19
theorem q11EdgeS001G025082F04LogP3_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F04LogP3 := by
  have hBridge1 : q11EdgeS001G025082F04LogP3 = N3.frac (496133004383849144873742901295006809672402043422117619813740394311561) (49731385804742280045222683284421687050579273347200362146634999877474447241) := rfl
  have hBridge2 : q11EdgeS001G025082F04LogP2 = N3.frac (6267082509453974799749307714697968855029174641) (13523435715157365953888636174931710657641972027761) := rfl
  have hBridge3 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt4 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge8 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge10 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge9.trans hBridge8
  have hInt11 : (13523435715157365953888636174931710657641972027761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (49731385804742280045222683284421687050579273347200362146634999877474447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6267082509453974799749307714697968855029174641 : Int) * (79164907057698076980121 : Int) * (49731385804742280045222683284421687050579273347200362146634999877474447241 : Int) = (496133004383849144873742901295006809672402043422117619813740394311561 : Int) * 13523435715157365953888636174931710657641972027761 * 3677422428163151064822681 := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogP2 * (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (496133004383849144873742901295006809672402043422117619813740394311561) (49731385804742280045222683284421687050579273347200362146634999877474447241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (49731385804742280045222683284421687050579273347200362146634999877474447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (49731385804742280045222683284421687050579273347200362146634999877474447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (496133004383849144873742901295006809672402043422117619813740394311561 : Int) * 49731385804742280045222683284421687050579273347200362146634999877474447241 = (496133004383849144873742901295006809672402043422117619813740394311561 : Int) * 49731385804742280045222683284421687050579273347200362146634999877474447241 := rfl
  have hBridge19 : (q11EdgeS001G025082F04LogP2 * (q11EdgeS001G025082F04LogY ^ 2)) = q11EdgeS001G025082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 2 q11EdgeS001G025082F04LogP2 q11EdgeS001G025082F04LogP3 q11EdgeS001G025082F04LogP2_exact hBridge19
theorem q11EdgeS001G025082F04LogP4_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F04LogP4 := by
  have hBridge1 : q11EdgeS001G025082F04LogP4 = N3.frac (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881) (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121) := rfl
  have hBridge2 : q11EdgeS001G025082F04LogP3 = N3.frac (496133004383849144873742901295006809672402043422117619813740394311561) (49731385804742280045222683284421687050579273347200362146634999877474447241) := rfl
  have hBridge3 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt4 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge8 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge10 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge9.trans hBridge8
  have hInt11 : (49731385804742280045222683284421687050579273347200362146634999877474447241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (496133004383849144873742901295006809672402043422117619813740394311561 : Int) * (79164907057698076980121 : Int) * (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 : Int) = (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881 : Int) * 49731385804742280045222683284421687050579273347200362146634999877474447241 * 3677422428163151064822681 := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogP3 * (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881) (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881 : Int) * 182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 = (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881 : Int) * 182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 := rfl
  have hBridge19 : (q11EdgeS001G025082F04LogP3 * (q11EdgeS001G025082F04LogY ^ 2)) = q11EdgeS001G025082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 3 q11EdgeS001G025082F04LogP3 q11EdgeS001G025082F04LogP4 q11EdgeS001G025082F04LogP3_exact hBridge19
theorem q11EdgeS001G025082F04LogP5_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F04LogP5 := by
  have hBridge1 : q11EdgeS001G025082F04LogP5 = N3.frac (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601) (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401) := rfl
  have hBridge2 : q11EdgeS001G025082F04LogP4 = N3.frac (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881) (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121) := rfl
  have hBridge3 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt4 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge8 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge10 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge9.trans hBridge8
  have hInt11 : (182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39276323180303930135277421046092229698259975719281060622465121347699698354548463269677478881 : Int) * (79164907057698076980121 : Int) * (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 : Int) = (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601 : Int) * 182883313541993817947310015204868247554069645373025590955157960961158749661761775182381570154673121 * 3677422428163151064822681 := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogP4 * (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601) (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601 : Int) * 672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 = (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601 : Int) * 672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 := rfl
  have hBridge19 : (q11EdgeS001G025082F04LogP4 * (q11EdgeS001G025082F04LogY ^ 2)) = q11EdgeS001G025082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 4 q11EdgeS001G025082F04LogP4 q11EdgeS001G025082F04LogP5 q11EdgeS001G025082F04LogP4_exact hBridge19
theorem q11EdgeS001G025082F04LogP6_exact : (q11EdgeS001G025082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F04LogP6 := by
  have hBridge1 : q11EdgeS001G025082F04LogP6 = N3.frac (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721) (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081) := rfl
  have hBridge2 : q11EdgeS001G025082F04LogP5 = N3.frac (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601) (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401) := rfl
  have hBridge3 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hInt4 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge8 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge10 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge9.trans hBridge8
  have hInt11 : (672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3109306474136873179247021472160329306205059204895766681936312405347433581385818943003521765984283107303893234324601 : Int) * (79164907057698076980121 : Int) * (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 : Int) = (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721 : Int) * 672539198956121793299463299530970449401633239755788809335193199910002486686063985210496891606672550367700204779767381857401 * 3677422428163151064822681 := rfl
  have hBridge15 : (q11EdgeS001G025082F04LogP5 * (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721) (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721 : Int) * 2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 = (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721 : Int) * 2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 := rfl
  have hBridge19 : (q11EdgeS001G025082F04LogP5 * (q11EdgeS001G025082F04LogY ^ 2)) = q11EdgeS001G025082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04LogY ^ 2) 5 q11EdgeS001G025082F04LogP5 q11EdgeS001G025082F04LogP6 q11EdgeS001G025082F04LogP5_exact hBridge19
def q11EdgeS001G025082F04LogPositive : QI := ⟨((132742190805 : Rat) / 34359738368), ((1061937526457 : Rat) / 274877906944)⟩
theorem q11EdgeS001G025082F04LogPositive_exact : logPos q11EdgeS001G025082F04LogArgument q11EdgeS001G025082F04LogK = q11EdgeS001G025082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082F04LogArgument q11EdgeS001G025082F04LogK q11EdgeS001G025082F04LogDown q11EdgeS001G025082F04LogUp q11EdgeS001G025082F04LogY q11EdgeS001G025082F04LogH0 q11EdgeS001G025082F04LogP6 q11EdgeS001G025082F04LogPositive
    q11EdgeS001G025082F04LogDown_exact q11EdgeS001G025082F04LogUp_exact q11EdgeS001G025082F04LogY_exact q11EdgeS001G025082F04LogH0_exact q11EdgeS001G025082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04LogDown = N3.frac (818149037765) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082F04LogUp = N3.frac (409074518883) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G025082F04LogY = N3.frac (-281362590011) (1917660665541) := rfl
  have hBridge7 : q11EdgeS001G025082F04LogH0 = N3.frac (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124) (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795) := rfl
  have hBridge8 : q11EdgeS001G025082F04LogP6 = N3.frac (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721) (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (818149037765 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 818149037764 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1917660665541 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1917660665540 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-281362590011 : Int) * 1 < (0 : Int) * 1917660665541 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 281362590010 rfl
  have hBridge16 : q11EdgeS001G025082F04LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G025082F04LogY) = N3.frac (281362590011) (1917660665541) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-281362590011) (1917660665541))
  have hInt18 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-281362590011 : Int) * (86936655971392728821564430889328926316545976136417298319213842381909075145833336247851981453790775067087573449790685163345124 : Int) * (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) = (-24460722691006327304088336143934798810125153889302570113397243737937058793737295021640682137196909586974881948386305443381054689307956364 : Int) * 1917660665541 * 86309197199368963473431123439807874339876265768659563864683127321783652458044878102013767756189643963854859613403480671699795 := rfl
  have hBridge22 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0) = N3.frac (-24460722691006327304088336143934798810125153889302570113397243737937058793737295021640682137196909586974881948386305443381054689307956364) (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-24460722691006327304088336143934798810125153889302570113397243737937058793737295021640682137196909586974881948386305443381054689307956364 : Int) * (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) = (-48921445382012654608176672287869597620250307778605140226794487475874117587474590043281364274393819173949763896772610886762109378615912728 : Int) * 1 * 165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) = N3.frac (-48921445382012654608176672287869597620250307778605140226794487475874117587474590043281364274393819173949763896772610886762109378615912728) (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (4742778942300878629213716342897867096149768530018209779193301233350656992006176094295740496228016348246907241152937868020776792441725929833794981898855442900821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (281362590011 : Int) * (246147958038944474805422698706638103606206531694768211584771102546548798548664767966995217193728651008353866962253976320852777887138256721 : Int) * (4742778942300878629213716342897867096149768530018209779193301233350656992006176094295740496228016348246907241152937868020776792441725929833794981898855442900821 : Int) = (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * 1917660665541 * 2473210734060121957023710638684889352215629552202111936968764322779992722738670781096779499127213228425418469213262230717133641380581078898492512081 := rfl
  have hBridge32 : ((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) = N3.frac (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931) (4742778942300878629213716342897867096149768530018209779193301233350656992006176094295740496228016348246907241152937868020776792441725929833794981898855442900821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1917660665541 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-281362590011 : Int) * (-281362590011 : Int) * (3677422428163151064822681 : Int) = (79164907057698076980121 : Int) * 1917660665541 * 1917660665541 := rfl
  have hBridge37 : (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) = N3.frac (79164907057698076980121) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G025082F04LogY ^ 2) = (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogY) := pow_two q11EdgeS001G025082F04LogY
  have hBridge39 : (q11EdgeS001G025082F04LogY ^ 2) = N3.frac (79164907057698076980121) (3677422428163151064822681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3677422428163151064822681 - (79164907057698076980121 : Int) * 1) * (3677422428163151064822681 : Int) = (3598257521105452987842560 : Int) * 1 * 3677422428163151064822681 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2)) = N3.frac (3598257521105452987842560) (3677422428163151064822681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (4742778942300878629213716342897867096149768530018209779193301233350656992006176094295740496228016348246907241152937868020776792441725929833794981898855442900821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3677422428163151064822681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4640679805882113342782943924321551576690261108660563628166381152030717382848156921316496258178115389806112350561155956658893352109854381708434873747868965928960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3598257521105452987842560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * 3677422428163151064822681 * (4640679805882113342782943924321551576690261108660563628166381152030717382848156921316496258178115389806112350561155956658893352109854381708434873747868965928960 : Int) = (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * 4742778942300878629213716342897867096149768530018209779193301233350656992006176094295740496228016348246907241152937868020776792441725929833794981898855442900821 * (3598257521105452987842560 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))) = N3.frac (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931) (4640679805882113342782943924321551576690261108660563628166381152030717382848156921316496258178115389806112350561155956658893352109854381708434873747868965928960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4640679805882113342782943924321551576690261108660563628166381152030717382848156921316496258178115389806112350561155956658893352109854381708434873747868965928960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * (2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 : Int) = (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * 1 * 4640679805882113342782943924321551576690261108660563628166381152030717382848156921316496258178115389806112350561155956658893352109854381708434873747868965928960 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2)))) = N3.frac (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931) (2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (6 : Rat) = N3.frac (6) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (6 : Int)
  have hBridge61 : (q11EdgeS001G025082F04LogK : Rat) = (6 : Rat) := by simp only [q11EdgeS001G025082F04LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS001G025082F04LogK : Rat) = N3.frac (6) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (6 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G025082F04LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((409074518883 : Int) * 1099511627776 - (818149037765 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G025082F04LogUp - q11EdgeS001G025082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (818149037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (818149037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (818149037765 : Int) = (1 : Int) * 1099511627776 * (818149037765 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G025082F04LogUp - q11EdgeS001G025082F04LogDown) / q11EdgeS001G025082F04LogDown) = N3.frac (1) (818149037765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-48921445382012654608176672287869597620250307778605140226794487475874117587474590043281364274393819173949763896772610886762109378615912728 : Int) * 2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 - (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * 165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095) * (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) = (-52809587642085775222828298972725888770967877288203472488110628488999297051072088225843993066648916525050269078441796819318482160332990009245799894685189681703791 : Int) * 165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 * 2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) = N3.frac (-52809587642085775222828298972725888770967877288203472488110628488999297051072088225843993066648916525050269078441796819318482160332990009245799894685189681703791) (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (6 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G025082F04LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-52809587642085775222828298972725888770967877288203472488110628488999297051072088225843993066648916525050269078441796819318482160332990009245799894685189681703791 : Int) * 500000000000000000000 + (2079441541679835928251 : Int) * 178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960) * (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 : Int) = (65826619610484595687583013925461178562071594423394359418481913166948927088496004897435578079095423413697487836665364344760532036593684865178342061528225842487734583939059361217 : Int) * 178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogK : Rat) * L2.lo)) = N3.frac (65826619610484595687583013925461178562071594423394359418481913166948927088496004897435578079095423413697487836665364344760532036593684865178342061528225842487734583939059361217) (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-48921445382012654608176672287869597620250307778605140226794487475874117587474590043281364274393819173949763896772610886762109378615912728 : Int) * 2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 + (69256826999756365835871865775748996709103628972225345309801652297085047649052596940978121274876972394047570806107103552018602334549328155863988213931 : Int) * 165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095) * (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) = (-52809587631420223864865818634001621441502531795001513626387925311289842597320990887889893137738285848719215329758470915177988213322125249725203358682135496758417 : Int) * 165511752543651299759679247246405293559779615849517495180203040004964879839908181520753938767679638865937743434166440709057758603453264095 * 2320339902941056671391471962160775788345130554330281814083190576015358691424078460658248129089057694903056175280577978329446676054927190854217436873934482964480 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) = N3.frac (-52809587631420223864865818634001621441502531795001513626387925311289842597320990887889893137738285848719215329758470915177988213322125249725203358682135496758417) (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (818149037765 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-52809587631420223864865818634001621441502531795001513626387925311289842597320990887889893137738285848719215329758470915177988213322125249725203358682135496758417 : Int) * 818149037765 + (1 : Int) * 178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960) * (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) = (-52809587631201845349119424375089657785400682054897669928404092971062112262561739789304505508597968753109757484284896063669216293900851304378061398402334858155153 : Int) * 178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 * 818149037765 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogUp - q11EdgeS001G025082F04LogDown) / q11EdgeS001G025082F04LogDown)) = N3.frac (-52809587631201845349119424375089657785400682054897669928404092971062112262561739789304505508597968753109757484284896063669216293900851304378061398402334858155153) (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (6 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G025082F04LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-52809587631201845349119424375089657785400682054897669928404092971062112262561739789304505508597968753109757484284896063669216293900851304378061398402334858155153 : Int) * 250000000000000000000 + (1039720770839917964127 : Int) * 178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960) * (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 : Int) = (65826619611522568125897534917053108872106351587379047316538132824278274220856156425093905493940782454984397152708840965500895903343616747164573184557956752381083893463190919743 : Int) * 178666172526461363697143341086379735702575052683431699684405674353182619239654041470685105939857442507535325496604504331367394056229393695774742639292955188264960 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogUp - q11EdgeS001G025082F04LogDown) / q11EdgeS001G025082F04LogDown)) + ((q11EdgeS001G025082F04LogK : Rat) * L2.hi)) = N3.frac (65826619611522568125897534917053108872106351587379047316538132824278274220856156425093905493940782454984397152708840965500895903343616747164573184557956752381083893463190919743) (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (4247750105760 : Int) * 17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 ≤ (65826619610484595687583013925461178562071594423394359418481913166948927088496004897435578079095423413697487836665364344760532036593684865178342061528225842487734583939059361217 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1347423148681789811240261473410434769206622878062446738689975098865575933140671330901787450064224432063005543349049806141144196192100348171295401662248741485264237994434363392 rfl
  have hInt115 : (65826619610484595687583013925461178562071594423394359418481913166948927088496004897435578079095423413697487836665364344760532036593684865178342061528225842487734583939059361217 : Int) * 1099511627776 < ((4247750105760 : Int)+1) * 17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15691510846227626740077272123236802598668958165508233849498737436342422270103923383328283230540466358832010697400738891231997479397403292554292694888974554514735762005565636607 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogK : Rat) * L2.lo))) = N3.frac (4247750105760) 1099511627776 := root129_rdn_cert (4247750105760 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((4247750105828 : Int)-1) * 17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 < (65826619611522568125897534917053108872106351587379047316538132824278274220856156425093905493940782454984397152708840965500895903343616747164573184557956752381083893463190919743 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1001610727573606195930415230313727631224246089948869121245629676597627169373486935673798654078393365158728669550484478891818231495470521328846512828369780928814105688505581567 rfl
  have hInt119 : (65826619611522568125897534917053108872106351587379047316538132824278274220856156425093905493940782454984397152708840965500895903343616747164573184557956752381083893463190919743 : Int) * 1099511627776 ≤ (4247750105828 : Int) * 17038933994909416551317533596647237367875581043570680588188712535207998203244594714230070680604690790895016240749788697373141675589503640725588096551223296000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16037323267335810355387118366333509736651334953621811466943082858610371033871107778556272026526297425736287571199304218481323444094033119396741583722853515071185894311494418432 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogUp - q11EdgeS001G025082F04LogDown) / q11EdgeS001G025082F04LogDown)) + ((q11EdgeS001G025082F04LogK : Rat) * L2.hi))) = N3.frac (4247750105828) 1099511627776 := root129_rup_cert (4247750105828 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G025082F04LogPositive.lo = N3.frac (132742190805) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G025082F04LogPositive.hi = N3.frac (1061937526457) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (4247750105760 : Int) * 34359738368 = (132742190805 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) - ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogK : Rat) * L2.lo))) = q11EdgeS001G025082F04LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (4247750105828 : Int) * 274877906944 = (1061937526457 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G025082F04LogY * q11EdgeS001G025082F04LogH0)) + ((2 : Rat) * (((-q11EdgeS001G025082F04LogY) * q11EdgeS001G025082F04LogP6) / ((1 : Rat) - (q11EdgeS001G025082F04LogY ^ 2))))) + ((q11EdgeS001G025082F04LogUp - q11EdgeS001G025082F04LogDown) / q11EdgeS001G025082F04LogDown)) + ((q11EdgeS001G025082F04LogK : Rat) * L2.hi))) = q11EdgeS001G025082F04LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G025082F04LogValue : QI := ⟨((132742190805 : Rat) / 34359738368), ((1061937526457 : Rat) / 274877906944)⟩
theorem q11EdgeS001G025082F04LogValue_exact : logI q11EdgeS001G025082F04LogArgument = q11EdgeS001G025082F04LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082F04LogArgument q11EdgeS001G025082F04LogK q11EdgeS001G025082F04LogPositive q11EdgeS001G025082F04LogValue q11EdgeS001G025082F04LogK_exact q11EdgeS001G025082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04LogArgument = N3.frac (74786929498069259118652963000289763600961241) (1570410287297381224857460033634556025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1570410287297381224857460033634556025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1570410287297381224857460033634556024999999 rfl
  have hInt7 : (0 : Int) * 1570410287297381224857460033634556025000000 < (74786929498069259118652963000289763600961241 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74786929498069259118652963000289763600961240 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F04LogPositive.lo = N3.frac (132742190805) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G025082F04LogPositive.hi = N3.frac (1061937526457) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G025082F04LogValue.lo = N3.frac (132742190805) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G025082F04LogValue.hi = N3.frac (1061937526457) (274877906944) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (132742190805 : Int) * 34359738368 = (132742190805 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G025082F04LogPositive.lo = q11EdgeS001G025082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1061937526457 : Int) * 274877906944 = (1061937526457 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G025082F04LogPositive.hi = q11EdgeS001G025082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082F04AtanMagnitude : Rat := ((8646745891605607353829 : Rat) / 143927009525000000000)
def q11EdgeS001G025082F04AtanReduced : Rat := ((143927009525000000000 : Rat) / 8646745891605607353829)
def q11EdgeS001G025082F04AtanRatio : Rat := ((143927009525000000000 : Rat) / 8646745891605607353829)
def q11EdgeS001G025082F04AtanDown : Rat := ((9150807859 : Rat) / 549755813888)
def q11EdgeS001G025082F04AtanUp : Rat := ((18301615719 : Rat) / 1099511627776)
def q11EdgeS001G025082F04AtanIndex : Nat := 0
theorem q11EdgeS001G025082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082F04AtanArgument = q11EdgeS001G025082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082F04AtanArgument = N3.frac (8646745891605607353829) (143927009525000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (0 : Int) * 143927009525000000000 ≤ (8646745891605607353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8646745891605607353829 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082F04AtanMagnitude = N3.frac (8646745891605607353829) (143927009525000000000) := rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8646745891605607353829 : Int) * 143927009525000000000 = (8646745891605607353829 : Int) * 143927009525000000000 := rfl
  have hBridge11 : q11EdgeS001G025082F04AtanArgument = q11EdgeS001G025082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082F04AtanMagnitude = q11EdgeS001G025082F04AtanReduced := by
  have hBridge1 : q11EdgeS001G025082F04AtanMagnitude = N3.frac (8646745891605607353829) (143927009525000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt5 : (1 : Int) * 143927009525000000000 < (8646745891605607353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8502818882080607353828 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (143927009525000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 143927009525000000000 * (8646745891605607353829 : Int) = (143927009525000000000 : Int) * 1 * (8646745891605607353829 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082F04AtanMagnitude) = N3.frac (143927009525000000000) (8646745891605607353829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082F04AtanReduced = N3.frac (143927009525000000000) (8646745891605607353829) := rfl
  have hInt14 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (143927009525000000000 : Int) * 8646745891605607353829 = (143927009525000000000 : Int) * 8646745891605607353829 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082F04AtanMagnitude) = q11EdgeS001G025082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082F04AtanIndex_exact : atIdx q11EdgeS001G025082F04AtanReduced = q11EdgeS001G025082F04AtanIndex := by
  have hBridge1 : q11EdgeS001G025082F04AtanReduced = N3.frac (143927009525000000000) (8646745891605607353829) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8646745891605607353829 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8646745891605607353828 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (143927009525000000000 : Int) * 8 < (1 : Int) * 8646745891605607353829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7495329815405607353828 rfl
  have hBridge13 : q11EdgeS001G025082F04AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082F04AtanIndex]
theorem q11EdgeS001G025082F04AtanRatio_exact : (q11EdgeS001G025082F04AtanReduced - (q11EdgeS001G025082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082F04AtanReduced * ((q11EdgeS001G025082F04AtanIndex : Rat) / 4)) = q11EdgeS001G025082F04AtanRatio := by
  have hBridge1 : q11EdgeS001G025082F04AtanReduced = N3.frac (143927009525000000000) (8646745891605607353829) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082F04AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082F04AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082F04AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((143927009525000000000 : Int) * 1 - (0 : Int) * 8646745891605607353829) * (8646745891605607353829 : Int) = (143927009525000000000 : Int) * 8646745891605607353829 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082F04AtanReduced - ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (143927009525000000000) (8646745891605607353829) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (143927009525000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 8646745891605607353829 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082F04AtanReduced * ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082F04AtanReduced * ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (143927009525000000000 : Int) * 1 * (8646745891605607353829 : Int) = (143927009525000000000 : Int) * 8646745891605607353829 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F04AtanReduced - ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F04AtanReduced * ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (143927009525000000000) (8646745891605607353829) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082F04AtanRatio = N3.frac (143927009525000000000) (8646745891605607353829) := rfl
  have hInt35 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (8646745891605607353829 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (143927009525000000000 : Int) * 8646745891605607353829 = (143927009525000000000 : Int) * 8646745891605607353829 := rfl
  have hBridge38 : ((q11EdgeS001G025082F04AtanReduced - ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082F04AtanReduced * ((q11EdgeS001G025082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082F04AtanDown_exact : rdn q11EdgeS001G025082F04AtanRatio = q11EdgeS001G025082F04AtanDown := by
  have hBridge1 : q11EdgeS001G025082F04AtanRatio = N3.frac (143927009525000000000) (8646745891605607353829) := rfl
  have hInt2 : 0 < (8646745891605607353829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (18301615718 : Int) * 8646745891605607353829 ≤ (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4403498762626786115778 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 < ((18301615718 : Int)+1) * 8646745891605607353829 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4243247128978821238050 rfl
  have hBridge5 : (rdn q11EdgeS001G025082F04AtanRatio) = N3.frac (18301615718) 1099511627776 := root129_rdn_cert (18301615718 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18301615718 : Int) * 549755813888 = (9150807859 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082F04AtanRatio) = q11EdgeS001G025082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082F04AtanUp_exact : rup q11EdgeS001G025082F04AtanRatio = q11EdgeS001G025082F04AtanUp := by
  have hBridge1 : q11EdgeS001G025082F04AtanRatio = N3.frac (143927009525000000000) (8646745891605607353829) := rfl
  have hInt2 : 0 < (8646745891605607353829 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((18301615719 : Int)-1) * 8646745891605607353829 < (143927009525000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4403498762626786115777 rfl
  have hInt4 : (143927009525000000000 : Int) * 1099511627776 ≤ (18301615719 : Int) * 8646745891605607353829 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4243247128978821238051 rfl
  have hBridge5 : (rup q11EdgeS001G025082F04AtanRatio) = N3.frac (18301615719) 1099511627776 := root129_rup_cert (18301615719 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082F04AtanUp = N3.frac (18301615719) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (18301615719 : Int) * 1099511627776 = (18301615719 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082F04AtanRatio) = q11EdgeS001G025082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082F04AtanH0 : Rat := ((8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117 : Rat) / (3465 * 2 ^ 390))
def q11EdgeS001G025082F04AtanH1 : Rat := ((9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403 : Rat) / (3465 * 2 ^ 312))
def q11EdgeS001G025082F04AtanH2 : Rat := ((19127855490377676336326273192678605778735813604969522417639153434149623517 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G025082F04AtanH3 : Rat := ((9041093103555415706457374158104094007263281026479 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G025082F04AtanH4 : Rat := ((3323792368379979204967055 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G025082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082F04AtanP1 : Rat := ((83737284472336163881 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G025082F04AtanP2 : Rat := ((7011932810800951219849130117818888982161 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G025082F04AtanP3 : Rat := ((587160212478946965011692108078099350689082175279343381526841 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G025082F04AtanP4 : Rat := ((49167201743186928375980800302764676151158768664782164692653340850778678576229921 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G025082F04AtanP5 : Rat := ((4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G025082F04AtanP6 : Rat := ((344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G025082F04AtanH6_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 6 0 = q11EdgeS001G025082F04AtanH6 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082F04AtanH5_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 5 1 = q11EdgeS001G025082F04AtanH5 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F04AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-83737284472336163881 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH6)) = q11EdgeS001G025082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F04AtanDown ^ 2) 5 0 q11EdgeS001G025082F04AtanH6 q11EdgeS001G025082F04AtanH5 q11EdgeS001G025082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d97f96d18399ea34 : q11EdgeS001G025082F04AtanH4 = N3.frac (3323792368379979204967055) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanH4_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 4 2 = q11EdgeS001G025082F04AtanH4 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH4 = N3.frac (3323792368379979204967055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d97f96d18399ea34
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F04AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-83737284472336163881 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-83737284472336163881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH5) = N3.frac (-83737284472336163881) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-83737284472336163881 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323792368379979204967055 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH5)) = N3.frac (3323792368379979204967055) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323792368379979204967055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323792368379979204967055 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH5)) = q11EdgeS001G025082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F04AtanDown ^ 2) 4 1 q11EdgeS001G025082F04AtanH5 q11EdgeS001G025082F04AtanH4 q11EdgeS001G025082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e993c8eb1008991c : q11EdgeS001G025082F04AtanH3 = N3.frac (9041093103555415706457374158104094007263281026479) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanH3_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 3 3 = q11EdgeS001G025082F04AtanH3 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH3 = N3.frac (9041093103555415706457374158104094007263281026479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e993c8eb1008991c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F04AtanH4 = N3.frac (3323792368379979204967055) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d97f96d18399ea34
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-83737284472336163881 : Int) * (3323792368379979204967055 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-278325347078014275417963475415310979685940455 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH4) = N3.frac (-278325347078014275417963475415310979685940455) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-278325347078014275417963475415310979685940455 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9041093103555415706457374158104094007263281026479 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH4)) = N3.frac (9041093103555415706457374158104094007263281026479) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9041093103555415706457374158104094007263281026479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9041093103555415706457374158104094007263281026479 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH4)) = q11EdgeS001G025082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F04AtanDown ^ 2) 3 2 q11EdgeS001G025082F04AtanH4 q11EdgeS001G025082F04AtanH3 q11EdgeS001G025082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_037621ae76dd1576 : q11EdgeS001G025082F04AtanH2 = N3.frac (19127855490377676336326273192678605778735813604969522417639153434149623517) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanH2_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 2 4 = q11EdgeS001G025082F04AtanH2 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH2 = N3.frac (19127855490377676336326273192678605778735813604969522417639153434149623517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_037621ae76dd1576
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F04AtanH3 = N3.frac (9041093103555415706457374158104094007263281026479) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_e993c8eb1008991c
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-83737284472336163881 : Int) * (9041093103555415706457374158104094007263281026479 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-757076585153296488574011510661755091732093177357822654272742844404999 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH3) = N3.frac (-757076585153296488574011510661755091732093177357822654272742844404999) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-757076585153296488574011510661755091732093177357822654272742844404999 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19127855490377676336326273192678605778735813604969522417639153434149623517 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH3)) = N3.frac (19127855490377676336326273192678605778735813604969522417639153434149623517) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19127855490377676336326273192678605778735813604969522417639153434149623517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19127855490377676336326273192678605778735813604969522417639153434149623517 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH3)) = q11EdgeS001G025082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F04AtanDown ^ 2) 2 3 q11EdgeS001G025082F04AtanH3 q11EdgeS001G025082F04AtanH2 q11EdgeS001G025082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_2b1dd0504252bcf8 : q11EdgeS001G025082F04AtanH1 = N3.frac (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403) (((3465 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanH1_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 1 5 = q11EdgeS001G025082F04AtanH1 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH1 = N3.frac (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b1dd0504252bcf8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F04AtanH2 = N3.frac (19127855490377676336326273192678605778735813604969522417639153434149623517) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_037621ae76dd1576
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-83737284472336163881 : Int) * (19127855490377676336326273192678605778735813604969522417639153434149623517 : Int) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (-1601714676543492636230148403575897381041061013277949589950970137303272824530708343400163589477 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH2) = N3.frac (-1601714676543492636230148403575897381041061013277949589950970137303272824530708343400163589477) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) + (-1601714676543492636230148403575897381041061013277949589950970137303272824530708343400163589477 : Int) * 3) * (((3465 * 2 ^ 312 : Nat) : Int) : Int) = (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403 : Int) * 3 * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH2)) = N3.frac (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403) (((3465 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) = (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403 : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH2)) = q11EdgeS001G025082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F04AtanDown ^ 2) 1 4 q11EdgeS001G025082F04AtanH2 q11EdgeS001G025082F04AtanH1 q11EdgeS001G025082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ef40694a1f4fa32e : q11EdgeS001G025082F04AtanH0 = N3.frac (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117) (((3465 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanH0_exact : hsum (-q11EdgeS001G025082F04AtanDown ^ 2) 0 6 = q11EdgeS001G025082F04AtanH0 := by
  have hBridge1 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge8 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (-83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082F04AtanH0 = N3.frac (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef40694a1f4fa32e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082F04AtanH1 = N3.frac (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403) (((3465 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_2b1dd0504252bcf8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-83737284472336163881 : Int) * (9635371045044750043169434189978583057174129733213026539819553158904352130599843648205510814581403 : Int) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (-806839806195423224060390460254706255583946833696473170284870144016481696228481500288520213697449351812891371822905043 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH1) = N3.frac (-806839806195423224060390460254706255583946833696473170284870144016481696228481500288520213697449351812891371822905043) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) + (-806839806195423224060390460254706255583946833696473170284870144016481696228481500288520213697449351812891371822905043 : Int) * 1) * (((3465 * 2 ^ 390 : Nat) : Int) : Int) = (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117 : Int) * 1 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH1)) = N3.frac (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117) (((3465 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) = (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117 : Int) * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082F04AtanDown ^ 2)) * q11EdgeS001G025082F04AtanH1)) = q11EdgeS001G025082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082F04AtanDown ^ 2) 0 5 q11EdgeS001G025082F04AtanH1 q11EdgeS001G025082F04AtanH0 q11EdgeS001G025082F04AtanH1_exact hBridge33
theorem q11EdgeS001G025082F04AtanP0_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082F04AtanP0 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_12f6ac34ca59a69e : q11EdgeS001G025082F04AtanP1 = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanP1_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082F04AtanP1 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP1 = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12f6ac34ca59a69e
  have hBridge2 : q11EdgeS001G025082F04AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge10 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (83737284472336163881 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04AtanP0 * (q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (83737284472336163881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (83737284472336163881 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F04AtanP0 * (q11EdgeS001G025082F04AtanDown ^ 2)) = q11EdgeS001G025082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04AtanDown ^ 2) 0 q11EdgeS001G025082F04AtanP0 q11EdgeS001G025082F04AtanP1 q11EdgeS001G025082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_dc4fcd62a5811dea : q11EdgeS001G025082F04AtanP2 = N3.frac (7011932810800951219849130117818888982161) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanP2_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082F04AtanP2 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP2 = N3.frac (7011932810800951219849130117818888982161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc4fcd62a5811dea
  have hBridge2 : q11EdgeS001G025082F04AtanP1 = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_12f6ac34ca59a69e
  have hBridge3 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge10 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (83737284472336163881 : Int) * (83737284472336163881 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (7011932810800951219849130117818888982161 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04AtanP1 * (q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (7011932810800951219849130117818888982161) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7011932810800951219849130117818888982161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (7011932810800951219849130117818888982161 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F04AtanP1 * (q11EdgeS001G025082F04AtanDown ^ 2)) = q11EdgeS001G025082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04AtanDown ^ 2) 1 q11EdgeS001G025082F04AtanP1 q11EdgeS001G025082F04AtanP2 q11EdgeS001G025082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_17e81d8def18b530 : q11EdgeS001G025082F04AtanP3 = N3.frac (587160212478946965011692108078099350689082175279343381526841) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanP3_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082F04AtanP3 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP3 = N3.frac (587160212478946965011692108078099350689082175279343381526841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_17e81d8def18b530
  have hBridge2 : q11EdgeS001G025082F04AtanP2 = N3.frac (7011932810800951219849130117818888982161) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_dc4fcd62a5811dea
  have hBridge3 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge10 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7011932810800951219849130117818888982161 : Int) * (83737284472336163881 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (587160212478946965011692108078099350689082175279343381526841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04AtanP2 * (q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (587160212478946965011692108078099350689082175279343381526841) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (587160212478946965011692108078099350689082175279343381526841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (587160212478946965011692108078099350689082175279343381526841 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F04AtanP2 * (q11EdgeS001G025082F04AtanDown ^ 2)) = q11EdgeS001G025082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04AtanDown ^ 2) 2 q11EdgeS001G025082F04AtanP2 q11EdgeS001G025082F04AtanP3 q11EdgeS001G025082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_ef7a22c64afb937c : q11EdgeS001G025082F04AtanP4 = N3.frac (49167201743186928375980800302764676151158768664782164692653340850778678576229921) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanP4_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082F04AtanP4 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP4 = N3.frac (49167201743186928375980800302764676151158768664782164692653340850778678576229921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef7a22c64afb937c
  have hBridge2 : q11EdgeS001G025082F04AtanP3 = N3.frac (587160212478946965011692108078099350689082175279343381526841) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_17e81d8def18b530
  have hBridge3 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge10 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (587160212478946965011692108078099350689082175279343381526841 : Int) * (83737284472336163881 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (49167201743186928375980800302764676151158768664782164692653340850778678576229921 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04AtanP3 * (q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (49167201743186928375980800302764676151158768664782164692653340850778678576229921) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49167201743186928375980800302764676151158768664782164692653340850778678576229921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (49167201743186928375980800302764676151158768664782164692653340850778678576229921 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F04AtanP3 * (q11EdgeS001G025082F04AtanDown ^ 2)) = q11EdgeS001G025082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04AtanDown ^ 2) 3 q11EdgeS001G025082F04AtanP3 q11EdgeS001G025082F04AtanP4 q11EdgeS001G025082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_1ab39d9eae190593 : q11EdgeS001G025082F04AtanP5 = N3.frac (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanP5_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082F04AtanP5 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP5 = N3.frac (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ab39d9eae190593
  have hBridge2 : q11EdgeS001G025082F04AtanP4 = N3.frac (49167201743186928375980800302764676151158768664782164692653340850778678576229921) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_ef7a22c64afb937c
  have hBridge3 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge10 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49167201743186928375980800302764676151158768664782164692653340850778678576229921 : Int) * (83737284472336163881 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04AtanP4 * (q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F04AtanP4 * (q11EdgeS001G025082F04AtanDown ^ 2)) = q11EdgeS001G025082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04AtanDown ^ 2) 4 q11EdgeS001G025082F04AtanP4 q11EdgeS001G025082F04AtanP5 q11EdgeS001G025082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_c71b137c61df7a54 : q11EdgeS001G025082F04AtanP6 = N3.frac (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanP6_exact : (q11EdgeS001G025082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082F04AtanP6 := by
  have hBridge1 : q11EdgeS001G025082F04AtanP6 = N3.frac (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c71b137c61df7a54
  have hBridge2 : q11EdgeS001G025082F04AtanP5 = N3.frac (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_1ab39d9eae190593
  have hBridge3 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (9150807859 : Int) * (9150807859 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (83737284472336163881 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082F04AtanDown ^ 2) = (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanDown) := pow_two q11EdgeS001G025082F04AtanDown
  have hBridge10 : (q11EdgeS001G025082F04AtanDown ^ 2) = N3.frac (83737284472336163881) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4117127959077986346647292930114168147953799232684785407102201611805496229898030434517323716591683401 : Int) * (83737284472336163881 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082F04AtanP5 * (q11EdgeS001G025082F04AtanDown ^ 2)) = N3.frac (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082F04AtanP5 * (q11EdgeS001G025082F04AtanDown ^ 2)) = q11EdgeS001G025082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082F04AtanDown ^ 2) 5 q11EdgeS001G025082F04AtanP5 q11EdgeS001G025082F04AtanP6 q11EdgeS001G025082F04AtanP5_exact hBridge19
def q11EdgeS001G025082F04AtanSeries : QI := ⟨((314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Rat) / (45045 * 2 ^ 507)), ((314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G025082F04AtanShifted : QI := ⟨((314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Rat) / (45045 * 2 ^ 507)), ((314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Rat) / (45045 * 2 ^ 507))⟩
def q11EdgeS001G025082F04AtanPositive : QI := ⟨((559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721 : Rat) / (859165191650390625 * 2 ^ 507)), ((559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G025082F04AtanValue : QI := ⟨((1708808900415 : Rat) / 1099511627776), ((1708808900417 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_e266acb4a9ab44f0 : q11EdgeS001G025082F04AtanSeries.lo = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b9c9d92be5372db7 : q11EdgeS001G025082F04AtanSeries.hi = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanSeries_exact : atser q11EdgeS001G025082F04AtanRatio = q11EdgeS001G025082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082F04AtanRatio q11EdgeS001G025082F04AtanDown q11EdgeS001G025082F04AtanUp q11EdgeS001G025082F04AtanH0 q11EdgeS001G025082F04AtanP6 q11EdgeS001G025082F04AtanSeries
    q11EdgeS001G025082F04AtanDown_exact q11EdgeS001G025082F04AtanUp_exact q11EdgeS001G025082F04AtanH0_exact q11EdgeS001G025082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04AtanDown = N3.frac (9150807859) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G025082F04AtanUp = N3.frac (18301615719) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G025082F04AtanH0 = N3.frac (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117) (((3465 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_ef40694a1f4fa32e
  have hBridge7 : q11EdgeS001G025082F04AtanP6 = N3.frac (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_c71b137c61df7a54
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (9150807859 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9150807859 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082F04AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (9150807859 : Int) * (8736982054306244286890939542147593091158899033784720979913928675181514778350992943686939164469581443153464931758616611117 : Int) * (((3465 * 2 ^ 429 : Nat) : Int) : Int) = (79950444046487545013255460238178056596510956696144731257118559664416463685258909289543987341883139436449288640617647575977390368503 : Int) * 549755813888 * ((3465 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanH0) = N3.frac (79950444046487545013255460238178056596510956696144731257118559664416463685258909289543987341883139436449288640617647575977390368503) (((3465 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (9150807859 : Int) * (344757115118322147255433636609638478972379711598203927299545525057357392393563877077464294213473559121200253656403439281 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) = N3.frac (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) / (13 : Rat)) = N3.frac (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((79950444046487545013255460238178056596510956696144731257118559664416463685258909289543987341883139436449288640617647575977390368503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanH0) - ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) / (13 : Rat))) = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((79950444046487545013255460238178056596510956696144731257118559664416463685258909289543987341883139436449288640617647575977390368503 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (3154806118470910019998777402340429908529258508824997948217345837823147452086771147378970215280542068494980414671810077847204109379 : Int) * ((3465 * 2 ^ 429 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (314126007316723890827946968603561449938707926339351921213057166595381710782913208641495824735377445269851385282584016274022653493693145461846373976256415451 : Int) * ((3465 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanH0) + ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) / (13 : Rat))) = N3.frac (314126007316723890827946968603561449938707926339351921213057166595381710782913208641495824735377445269851385282584016274022653493693145461846373976256415451) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((18301615719 : Int) * 549755813888 - (9150807859 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G025082F04AtanUp - q11EdgeS001G025082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((314126007316723890827946968603561449938707926339351921213057166595381710782913208641495824735377445269851385282584016274022653493693145461846373976256415451 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 507 : Nat) : Int)) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanH0) + ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F04AtanUp - q11EdgeS001G025082F04AtanDown)) = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082F04AtanSeries.lo = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e266acb4a9ab44f0
  have hBridge52 : q11EdgeS001G025082F04AtanSeries.hi = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9c9d92be5372db7
  have hInt53 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanH0) - ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) / (13 : Rat))) = q11EdgeS001G025082F04AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanH0) + ((q11EdgeS001G025082F04AtanDown * q11EdgeS001G025082F04AtanP6) / (13 : Rat))) + (q11EdgeS001G025082F04AtanUp - q11EdgeS001G025082F04AtanDown)) = q11EdgeS001G025082F04AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_089148e7bb509cbb : q11EdgeS001G025082F04AtanShifted.lo = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44bcf308bf5280cb : q11EdgeS001G025082F04AtanShifted.hi = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanShifted_exact : atanS q11EdgeS001G025082F04AtanReduced = q11EdgeS001G025082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082F04AtanReduced q11EdgeS001G025082F04AtanRatio q11EdgeS001G025082F04AtanIndex q11EdgeS001G025082F04AtanSeries q11EdgeS001G025082F04AtanShifted
    q11EdgeS001G025082F04AtanIndex_exact q11EdgeS001G025082F04AtanRatio_exact q11EdgeS001G025082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04AtanSeries.lo = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e266acb4a9ab44f0
  have hBridge5 : q11EdgeS001G025082F04AtanSeries.hi = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_b9c9d92be5372db7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082F04AtanSeries.lo) = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) + (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * 1) * (((45045 * 2 ^ 507 : Nat) : Int) : Int) = (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * 1 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082F04AtanSeries.hi) = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082F04AtanShifted.lo = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_089148e7bb509cbb
  have hBridge17 : q11EdgeS001G025082F04AtanShifted.hi = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44bcf308bf5280cb
  have hInt18 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082F04AtanSeries.lo) = q11EdgeS001G025082F04AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) = (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082F04AtanSeries.hi) = q11EdgeS001G025082F04AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082F04AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_85b99a3cd0434e84 : q11EdgeS001G025082F04AtanPositive.lo = N3.frac (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_73b61fef768be7cc : q11EdgeS001G025082F04AtanPositive.hi = N3.frac (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G025082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082F04AtanPositive_exact : atanP q11EdgeS001G025082F04AtanMagnitude = q11EdgeS001G025082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082F04AtanMagnitude q11EdgeS001G025082F04AtanReduced q11EdgeS001G025082F04AtanShifted q11EdgeS001G025082F04AtanPositive
    q11EdgeS001G025082F04AtanReduced_exact q11EdgeS001G025082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04AtanMagnitude = N3.frac (8646745891605607353829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (1 : Int) * 143927009525000000000 < (8646745891605607353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8502818882080607353828 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082F04AtanShifted.lo = N3.frac (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_089148e7bb509cbb
  have hBridge24 : q11EdgeS001G025082F04AtanShifted.hi = N3.frac (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211) (((45045 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_44bcf308bf5280cb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (314126007333889316053653007429560479139883851173634831776575675566383996579583724995882585277164455574111028329568196463520182952717248741201054251112597211 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721 : Int) * 100000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F04AtanShifted.hi) = N3.frac (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 507 : Nat) : Int) - (314126007316723890827925105797160446532269334811953702033791058833915553547132062434839710323534483945800049018992122117487983279419469818006892851778418981 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847 : Int) * 200000000000000000000 * ((45045 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F04AtanShifted.lo) = N3.frac (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082F04AtanPositive.lo = N3.frac (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85b99a3cd0434e84
  have hBridge46 : q11EdgeS001G025082F04AtanPositive.hi = N3.frac (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b61fef768be7cc
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082F04AtanShifted.hi) = q11EdgeS001G025082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082F04AtanShifted.lo) = q11EdgeS001G025082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082F04AtanValue_exact : atanI q11EdgeS001G025082F04AtanArgument = q11EdgeS001G025082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082F04AtanArgument q11EdgeS001G025082F04AtanMagnitude q11EdgeS001G025082F04AtanPositive q11EdgeS001G025082F04AtanValue
    q11EdgeS001G025082F04AtanMagnitude_exact q11EdgeS001G025082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04AtanArgument = N3.frac (8646745891605607353829) (143927009525000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (143927009525000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143927009524999999999 rfl
  have hInt7 : (0 : Int) * 143927009525000000000 ≤ (8646745891605607353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8646745891605607353829 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082F04AtanPositive.lo = N3.frac (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_85b99a3cd0434e84
  have hBridge10 : q11EdgeS001G025082F04AtanPositive.hi = N3.frac (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_73b61fef768be7cc
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1708808900415 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19028635152248641824837697548974148023847938027559896522657967624309121706356441119376089838217905982597877413193744337297727690057414041353079072451665742201263275114496 rfl
  have hInt13 : (559471729375754294477686821675074568667026331914124129530330385257235831466232955748427067332815005384995180300668406760817970520701214473340831258421221376279081292288721 : Int) * 1099511627776 < ((1708808900415 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 340956423277150065535377463324070783156812806513479784732895889006282545429992595317921032497769283370091797114457484663215434714994850436398833831023534257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G025082F04AtanPositive.lo) = N3.frac (1708808900415) 1099511627776 := root129_rdn_cert (1708808900415 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1708808900417 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 19028637131745925950265682019871416578086927330093624572113943281149226723851150884972458059095459148249968300138510447769635530155792909428183414425407210190240871350271 rfl
  have hInt17 : (559471729376081698982846120091008489095299547389084163332023495665054334831473197233138002867166755824374487020414445199838197604149135896266869692351507765615777868524847 : Int) * 1099511627776 ≤ (1708808900417 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 340956421297652781409949478853173514602573817210946056683439913349442440412497885552324664276891730204439706227512718552743526874896471568323729489049792789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G025082F04AtanPositive.hi) = N3.frac (1708808900417) 1099511627776 := root129_rup_cert (1708808900417 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082F04AtanValue.lo = N3.frac (1708808900415) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082F04AtanValue.hi = N3.frac (1708808900417) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1708808900415 : Int) * 1099511627776 = (1708808900415 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082F04AtanPositive.lo) = q11EdgeS001G025082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1708808900417 : Int) * 1099511627776 = (1708808900417 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082F04AtanPositive.hi) = q11EdgeS001G025082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082F04 : EV := ⟨⟨((7264318297723 : Rat) / 1099511627776), ((7264318297959 : Rat) / 1099511627776)⟩, ⟨((132742190805 : Rat) / 68719476736), ((1061937526457 : Rat) / 549755813888)⟩, ⟨((1708808900415 : Rat) / 1099511627776), ((1708808900417 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082F04AtU_exact : edge q11EdgeS001G025082F04U q11EdgeS001G025082Y = q11EdgeS001G025082F04 := by
  refine q11Edge082_exact q11EdgeS001G025082F04U q11EdgeS001G025082Y q11EdgeS001G025082F04LogArgument q11EdgeS001G025082F04AtanArgument q11EdgeS001G025082F04LogValue q11EdgeS001G025082F04AtanValue q11EdgeS001G025082F04
    q11EdgeS001G025082F04LogArgument_exact q11EdgeS001G025082F04AtanArgument_exact q11EdgeS001G025082F04LogValue_exact q11EdgeS001G025082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082F04U = N3.frac (8646745891605607353829) (1253160120374639605000) := rfl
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
  have hInt18 : (0 : Int) * 1253160120374639605000 ≤ (8646745891605607353829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8646745891605607353829 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082F04LogValue.lo = N3.frac (132742190805) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G025082F04LogValue.hi = N3.frac (1061937526457) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (132742190805 : Int) * (68719476736 : Int) = (132742190805 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) = N3.frac (132742190805) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1061937526457 : Int) * (549755813888 : Int) = (1061937526457 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) = N3.frac (1061937526457) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082F04AtanValue.lo = N3.frac (1708808900415) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082F04AtanValue.hi = N3.frac (1708808900417) (1099511627776) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((132742190805 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (64022714069 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) - (1 : Rat)) = N3.frac (64022714069) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86116507738568005940181729280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (8646745891605607353829 : Int) * (64022714069 : Int) * (86116507738568005940181729280000 : Int) = (553588139845566266931277779320201 : Int) * 1253160120374639605000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) - (1 : Rat))) = N3.frac (553588139845566266931277779320201) (86116507738568005940181729280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1708808900415 : Int) * (4305825386928400297009086464 : Int) = (768574234020107754540234375 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.lo) = N3.frac (768574234020107754540234375) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86116507738568005940181729280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86116507738568005940181729280000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((553588139845566266931277779320201 : Int) * 4305825386928400297009086464 + (768574234020107754540234375 : Int) * 86116507738568005940181729280000) * (86116507738568005940181729280000 : Int) = (568959624525968422022082466820201 : Int) * 86116507738568005940181729280000 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.lo)) = N3.frac (568959624525968422022082466820201) (86116507738568005940181729280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1061937526457 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (512181712569 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) - (1 : Rat)) = N3.frac (512181712569) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (8646745891605607353829 : Int) * (512181712569 : Int) * (688932061908544047521453834240000 : Int) = (4428705118911524815607517559576701 : Int) * 1253160120374639605000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) - (1 : Rat))) = N3.frac (4428705118911524815607517559576701) (688932061908544047521453834240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1708808900417 : Int) * (4305825386928400297009086464 : Int) = (768574234021007298349765625 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.hi) = N3.frac (768574234021007298349765625) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((4428705118911524815607517559576701 : Int) * 4305825386928400297009086464 + (768574234021007298349765625 : Int) * 688932061908544047521453834240000) * (688932061908544047521453834240000 : Int) = (4551676996354885983343480059576701 : Int) * 688932061908544047521453834240000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.hi)) = N3.frac (4551676996354885983343480059576701) (688932061908544047521453834240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86116507738568005940181729280000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (7264318297723 : Int) * 86116507738568005940181729280000 ≤ (568959624525968422022082466820201 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 85418855222526702232685800062976 rfl
  have hInt80 : (568959624525968422022082466820201 : Int) * 1099511627776 < ((7264318297723 : Int)+1) * 86116507738568005940181729280000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 697652516041303707495929217023 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.lo))) = N3.frac (7264318297723) 1099511627776 := root129_rdn_cert (7264318297723 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688932061908544047521453834240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((7264318297959 : Int)-1) * 688932061908544047521453834240000 < (4551676996354885983343480059576701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 564925767956397585786111552126975 rfl
  have hInt84 : (4551676996354885983343480059576701 : Int) * 1099511627776 ≤ (7264318297959 : Int) * 688932061908544047521453834240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 124006293952146461735342282113024 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.hi))) = N3.frac (7264318297959) 1099511627776 := root129_rup_cert (7264318297959 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082F04.g.lo = N3.frac (7264318297723) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (7264318297723 : Int) * 1099511627776 = (7264318297723 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.lo))) = q11EdgeS001G025082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082F04.g.hi = N3.frac (7264318297959) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (7264318297959 : Int) * 1099511627776 = (7264318297959 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082F04AtanValue.hi))) = q11EdgeS001G025082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082F04.l.lo = N3.frac (132742190805) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (132742190805 : Int) * 68719476736 = (132742190805 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.lo) = q11EdgeS001G025082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082F04.l.hi = N3.frac (1061937526457) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1061937526457 : Int) * 549755813888 = (1061937526457 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082F04LogValue.hi) = q11EdgeS001G025082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082F04.a.lo = N3.frac (1708808900415) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1708808900415 : Int) * 1099511627776 = (1708808900415 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082F04AtanValue.lo = q11EdgeS001G025082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082F04.a.hi = N3.frac (1708808900417) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1708808900417 : Int) * 1099511627776 = (1708808900417 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082F04AtanValue.hi = q11EdgeS001G025082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082F04_exact : edge (q11EdgeS001G025082X + frequencyEdge 4) q11EdgeS001G025082Y = q11EdgeS001G025082F04 := by
  rw [q11EdgeS001G025082F04U_exact]
  exact q11EdgeS001G025082F04AtU_exact

end Li2Lean.P0.Q11Data
end
