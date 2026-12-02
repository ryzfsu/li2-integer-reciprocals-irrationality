/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G001.Coordinates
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
def q11EdgeS002G001082F03U : Rat := ((29597616991249710145581 : Rat) / 5019588331019675845000)
def q11EdgeS002G001082F03LogArgument : Rat := ((876532547394214955070231433490348084213827561 : Rat) / 25196267012908894844929516528876464025000000)
def q11EdgeS002G001082F03AtanArgument : Rat := ((29597616991249710145581 : Rat) / 716669961350000000000)
theorem q11EdgeS002G001082F03U_exact : q11EdgeS002G001082X + frequencyEdge 3 = q11EdgeS002G001082F03U := by
  have hBridge1 : q11EdgeS002G001082X = N3.frac (12029057832680844688081) (5019588331019675845000) := rfl
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12029057832680844688081 : Int) * 2 + (7 : Int) * 5019588331019675845000) * (5019588331019675845000 : Int) = (29597616991249710145581 : Int) * 5019588331019675845000 * 2 := rfl
  have hBridge7 : (q11EdgeS002G001082X + frequencyEdge 3) = N3.frac (29597616991249710145581) (5019588331019675845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G001082F03U = N3.frac (29597616991249710145581) (5019588331019675845000) := rfl
  have hInt9 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (29597616991249710145581 : Int) * 5019588331019675845000 = (29597616991249710145581 : Int) * 5019588331019675845000 := rfl
  have hBridge12 : (q11EdgeS002G001082X + frequencyEdge 3) = q11EdgeS002G001082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G001082F03LogArgument_exact : q11EdgeS002G001082F03U ^ 2 + q11EdgeS002G001082Y ^ 2 = q11EdgeS002G001082F03LogArgument := by
  have hBridge1 : q11EdgeS002G001082F03U = N3.frac (29597616991249710145581) (5019588331019675845000) := rfl
  have hInt2 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (29597616991249710145581 : Int) * (29597616991249710145581 : Int) * (25196267012908894844929516528876464025000000 : Int) = (876018931560713544576408933490348084213827561 : Int) * 5019588331019675845000 * 5019588331019675845000 := rfl
  have hBridge6 : (q11EdgeS002G001082F03U * q11EdgeS002G001082F03U) = N3.frac (876018931560713544576408933490348084213827561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03U ^ 2) = (q11EdgeS002G001082F03U * q11EdgeS002G001082F03U) := pow_two q11EdgeS002G001082F03U
  have hBridge8 : (q11EdgeS002G001082F03U ^ 2) = N3.frac (876018931560713544576408933490348084213827561) (25196267012908894844929516528876464025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt10 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (143333992270000000 : Int) * (143333992270000000 : Int) * (1007850680516355793797180661155058561 : Int) = (20544633340056419752900000000000000 : Int) * 1003917666203935169 * 1003917666203935169 := rfl
  have hBridge14 : (q11EdgeS002G001082Y * q11EdgeS002G001082Y) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G001082Y ^ 2) = (q11EdgeS002G001082Y * q11EdgeS002G001082Y) := pow_two q11EdgeS002G001082Y
  have hBridge16 : (q11EdgeS002G001082Y ^ 2) = N3.frac (20544633340056419752900000000000000) (1007850680516355793797180661155058561) := hBridge15.trans hBridge14
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1007850680516355793797180661155058561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((876018931560713544576408933490348084213827561 : Int) * 1007850680516355793797180661155058561 + (20544633340056419752900000000000000 : Int) * 25196267012908894844929516528876464025000000) * (25196267012908894844929516528876464025000000 : Int) = (876532547394214955070231433490348084213827561 : Int) * 25196267012908894844929516528876464025000000 * 1007850680516355793797180661155058561 := rfl
  have hBridge21 : ((q11EdgeS002G001082F03U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = N3.frac (876532547394214955070231433490348084213827561) (25196267012908894844929516528876464025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G001082F03LogArgument = N3.frac (876532547394214955070231433490348084213827561) (25196267012908894844929516528876464025000000) := rfl
  have hInt23 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (876532547394214955070231433490348084213827561 : Int) * 25196267012908894844929516528876464025000000 = (876532547394214955070231433490348084213827561 : Int) * 25196267012908894844929516528876464025000000 := rfl
  have hBridge26 : ((q11EdgeS002G001082F03U ^ 2) + (q11EdgeS002G001082Y ^ 2)) = q11EdgeS002G001082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G001082F03AtanArgument_exact : q11EdgeS002G001082F03U / q11EdgeS002G001082Y = q11EdgeS002G001082F03AtanArgument := by
  have hBridge1 : q11EdgeS002G001082F03U = N3.frac (29597616991249710145581) (5019588331019675845000) := rfl
  have hBridge2 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
  have hInt3 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (143333992270000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (29597616991249710145581 : Int) * 1003917666203935169 * (716669961350000000000 : Int) = (29597616991249710145581 : Int) * 5019588331019675845000 * (143333992270000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G001082F03U / q11EdgeS002G001082Y) = N3.frac (29597616991249710145581) (716669961350000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G001082F03AtanArgument = N3.frac (29597616991249710145581) (716669961350000000000) := rfl
  have hInt10 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (29597616991249710145581 : Int) * 716669961350000000000 = (29597616991249710145581 : Int) * 716669961350000000000 := rfl
  have hBridge13 : (q11EdgeS002G001082F03U / q11EdgeS002G001082Y) = q11EdgeS002G001082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G001082F03LogK : Int := 5
def q11EdgeS002G001082F03LogDown : Rat := ((1195313138413 : Rat) / 1099511627776)
def q11EdgeS002G001082F03LogUp : Rat := ((597656569207 : Rat) / 549755813888)
def q11EdgeS002G001082F03LogY : Rat := ((95801510637 : Rat) / 2294824766189)
theorem q11EdgeS002G001082F03LogK_exact : logRed q11EdgeS002G001082F03LogArgument = q11EdgeS002G001082F03LogK := by
  have hBridge1 : q11EdgeS002G001082F03LogArgument = N3.frac (876532547394214955070231433490348084213827561) (25196267012908894844929516528876464025000000) := rfl
  have hInt2 : (25196267012908894844929516528876464025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-11953934009740535644466742873807791044129959 : Int) * 876532547394214955070231433490348084213827561 + (415855738612865789830577586791272625706573940 : Int) * 25196267012908894844929516528876464025000000 = 1 := rfl
  have hBridge4 : q11EdgeS002G001082F03LogArgument.num = (876532547394214955070231433490348084213827561 : Int) ∧ q11EdgeS002G001082F03LogArgument.den = (25196267012908894844929516528876464025000000 : Nat) := N3.canonical hInt2 (-11953934009740535644466742873807791044129959) (415855738612865789830577586791272625706573940) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 149 ≤ 876532547394214955070231433490348084213827561 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (876532547394214955070231433490348084213827561 : Nat) < 2 ^ (149 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 876532547394214955070231433490348084213827561 = 149 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25196267012908894844929516528876464025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25196267012908894844929516528876464025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25196267012908894844929516528876464025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt13 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (806280544413084635037744528924046848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (876532547394214955070231433490348084213827561 : Int) * 1 * (806280544413084635037744528924046848800000000 : Int) = (876532547394214955070231433490348084213827561 : Int) * 25196267012908894844929516528876464025000000 * (32 : Int) := rfl
  have hBridge22 : (q11EdgeS002G001082F03LogArgument / pow2z (5 : Int)) = N3.frac (876532547394214955070231433490348084213827561) (806280544413084635037744528924046848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (806280544413084635037744528924046848800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806280544413084635037744528924046848799999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (876532547394214955070231433490348084213827561 : Int) * 3 ≤ (4 : Int) * 806280544413084635037744528924046848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 595524535469693674940283815225143142558517317 rfl
  have hBridge42 : (q11EdgeS002G001082F03LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (806280544413084635037744528924046848800000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 806280544413084635037744528924046848799999999 rfl
  have hInt45 : (2 : Int) * 806280544413084635037744528924046848800000000 ≤ (876532547394214955070231433490348084213827561 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017036553356475595135205242622950555041482683 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G001082F03LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (149 : Int) - 144 = 5 := rfl
  have he : (Nat.log2 q11EdgeS002G001082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G001082F03LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 876532547394214955070231433490348084213827561 : Int) - (Nat.log2 25196267012908894844929516528876464025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G001082F03LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS002G001082F03LogDown_exact : rdn (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK) = q11EdgeS002G001082F03LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogArgument = N3.frac (876532547394214955070231433490348084213827561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (806280544413084635037744528924046848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876532547394214955070231433490348084213827561 : Int) * 1 * (806280544413084635037744528924046848800000000 : Int) = (876532547394214955070231433490348084213827561 : Int) * 25196267012908894844929516528876464025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK) = N3.frac (876532547394214955070231433490348084213827561) (806280544413084635037744528924046848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (806280544413084635037744528924046848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1195313138413 : Int) * 806280544413084635037744528924046848800000000 ≤ (876532547394214955070231433490348084213827561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 310724205757752256891810315017787888081934336 rfl
  have hInt18 : (876532547394214955070231433490348084213827561 : Int) * 1099511627776 < ((1195313138413 : Int)+1) * 806280544413084635037744528924046848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 495556338655332378145934213906258960718065663 rfl
  have hBridge19 : (rdn (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK)) = N3.frac (1195313138413) 1099511627776 := root129_rdn_cert (1195313138413 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F03LogDown = N3.frac (1195313138413) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195313138413 : Int) * 1099511627776 = (1195313138413 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK)) = q11EdgeS002G001082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F03LogUp_exact : rup (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK) = q11EdgeS002G001082F03LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hInt3 : ((2 : Int) ^ 5) = 32 := rfl
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G001082F03LogK = pow2z (5 : Int) := by simp only [q11EdgeS002G001082F03LogK]
  have hBridge8 : pow2z q11EdgeS002G001082F03LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogArgument = N3.frac (876532547394214955070231433490348084213827561) (25196267012908894844929516528876464025000000) := rfl
  have hInt10 : (25196267012908894844929516528876464025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (806280544413084635037744528924046848800000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (876532547394214955070231433490348084213827561 : Int) * 1 * (806280544413084635037744528924046848800000000 : Int) = (876532547394214955070231433490348084213827561 : Int) * 25196267012908894844929516528876464025000000 * (32 : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK) = N3.frac (876532547394214955070231433490348084213827561) (806280544413084635037744528924046848800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (806280544413084635037744528924046848800000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1195313138414 : Int)-1) * 806280544413084635037744528924046848800000000 < (876532547394214955070231433490348084213827561 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 310724205757752256891810315017787888081934335 rfl
  have hInt18 : (876532547394214955070231433490348084213827561 : Int) * 1099511627776 ≤ (1195313138414 : Int) * 806280544413084635037744528924046848800000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 495556338655332378145934213906258960718065664 rfl
  have hBridge19 : (rup (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK)) = N3.frac (1195313138414) 1099511627776 := root129_rup_cert (1195313138414 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G001082F03LogUp = N3.frac (597656569207) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1195313138414 : Int) * 549755813888 = (597656569207 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G001082F03LogArgument / pow2z q11EdgeS002G001082F03LogK)) = q11EdgeS002G001082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G001082F03LogY_exact : logCoordinate q11EdgeS002G001082F03LogDown = q11EdgeS002G001082F03LogY := by
  have hBridge1 : q11EdgeS002G001082F03LogDown = N3.frac (1195313138413) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1195313138413 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (95801510637 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS002G001082F03LogDown - (1 : Rat)) = N3.frac (95801510637) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1195313138413 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2294824766189 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS002G001082F03LogDown + (1 : Rat)) = N3.frac (2294824766189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (95801510637 : Int) * 1099511627776 * (2294824766189 : Int) = (95801510637 : Int) * 1099511627776 * (2294824766189 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G001082F03LogDown - (1 : Rat)) / (q11EdgeS002G001082F03LogDown + (1 : Rat))) = N3.frac (95801510637) (2294824766189) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G001082F03LogDown = ((q11EdgeS002G001082F03LogDown - (1 : Rat)) / (q11EdgeS002G001082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G001082F03LogDown = N3.frac (95801510637) (2294824766189) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt23 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (95801510637 : Int) * 2294824766189 = (95801510637 : Int) * 2294824766189 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G001082F03LogDown = q11EdgeS002G001082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G001082F03LogH0 : Rat := ((222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676 : Rat) / 222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055)
def q11EdgeS002G001082F03LogH1 : Rat := ((42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927 : Rat) / 126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365)
def q11EdgeS002G001082F03LogH2 : Rat := ((1608536364302028394470580535045906989830822804577363309473192476253008264096 : Rat) / 8032668766333603259493134479957331007781405117705541233491547908443109289855)
def q11EdgeS002G001082F03LogH3 : Rat := ((305477991267892980666253278850595806017158648011175 : Rat) / 2135447201599515811635596900278564426657466803849757)
def q11EdgeS002G001082F03LogH4 : Rat := ((58011029147621364710732852 : Rat) / 521355850043925453240788379)
def q11EdgeS002G001082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F03LogP1 : Rat := ((9177929440331224145769 : Rat) / 5266220707514398517583721)
def q11EdgeS002G001082F03LogP2 : Rat := ((84234388811698617277494022513460403760601361 : Rat) / 27733080540253452099163596107513823722824244205841)
def q11EdgeS002G001082F03LogP3 : Rat := ((773097276963195819396933724151927457984734519765778860974963791609 : Rat) / 146048523024247331990784263271951472868752820321918931518028143789874714361)
def q11EdgeS002G001082F03LogP4 : Rat := ((7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321 : Rat) / 769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281)
def q11EdgeS002G001082F03LogP5 : Rat := ((65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849 : Rat) / 4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601)
def q11EdgeS002G001082F03LogP6 : Rat := ((597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881 : Rat) / 21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321)
theorem q11EdgeS002G001082F03LogH6_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 6 0 = q11EdgeS002G001082F03LogH6 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G001082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G001082F03LogH5_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 5 1 = q11EdgeS002G001082F03LogH5 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9177929440331224145769 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5266220707514398517583721 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH6)) = q11EdgeS002G001082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 5 0 q11EdgeS002G001082F03LogH6 q11EdgeS002G001082F03LogH5 q11EdgeS002G001082F03LogH6_exact hBridge32
theorem q11EdgeS002G001082F03LogH4_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 4 2 = q11EdgeS002G001082F03LogH4 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH4 = N3.frac (58011029147621364710732852) (521355850043925453240788379) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (57928427782658383693420931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9177929440331224145769 : Int) * (1 : Int) * (57928427782658383693420931 : Int) = (9177929440331224145769 : Int) * 5266220707514398517583721 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH5) = N3.frac (9177929440331224145769) (57928427782658383693420931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (57928427782658383693420931 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (521355850043925453240788379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 57928427782658383693420931 + (9177929440331224145769 : Int) * 9) * (521355850043925453240788379 : Int) = (58011029147621364710732852 : Int) * 9 * 57928427782658383693420931 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH5)) = N3.frac (58011029147621364710732852) (521355850043925453240788379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (521355850043925453240788379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (521355850043925453240788379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (58011029147621364710732852 : Int) * 521355850043925453240788379 = (58011029147621364710732852 : Int) * 521355850043925453240788379 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH5)) = q11EdgeS002G001082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 4 1 q11EdgeS002G001082F03LogH5 q11EdgeS002G001082F03LogH4 q11EdgeS002G001082F03LogH5_exact hBridge32
theorem q11EdgeS002G001082F03LogH3_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 3 3 = q11EdgeS002G001082F03LogH3 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH3 = N3.frac (305477991267892980666253278850595806017158648011175) (2135447201599515811635596900278564426657466803849757) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F03LogH4 = N3.frac (58011029147621364710732852) (521355850043925453240788379) := rfl
  have hInt19 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (521355850043925453240788379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (305063885942787973090799557182652060951066686264251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9177929440331224145769 : Int) * (58011029147621364710732852 : Int) * (305063885942787973090799557182652060951066686264251 : Int) = (59157903586429653636245952563392152298851678132 : Int) * 5266220707514398517583721 * 521355850043925453240788379 := rfl
  have hBridge23 : ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH4) = N3.frac (59157903586429653636245952563392152298851678132) (305063885942787973090799557182652060951066686264251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (305063885942787973090799557182652060951066686264251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2135447201599515811635596900278564426657466803849757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 305063885942787973090799557182652060951066686264251 + (59157903586429653636245952563392152298851678132 : Int) * 7) * (2135447201599515811635596900278564426657466803849757 : Int) = (305477991267892980666253278850595806017158648011175 : Int) * 7 * 305063885942787973090799557182652060951066686264251 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH4)) = N3.frac (305477991267892980666253278850595806017158648011175) (2135447201599515811635596900278564426657466803849757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2135447201599515811635596900278564426657466803849757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2135447201599515811635596900278564426657466803849757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (305477991267892980666253278850595806017158648011175 : Int) * 2135447201599515811635596900278564426657466803849757 = (305477991267892980666253278850595806017158648011175 : Int) * 2135447201599515811635596900278564426657466803849757 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH4)) = q11EdgeS002G001082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 3 2 q11EdgeS002G001082F03LogH4 q11EdgeS002G001082F03LogH3 q11EdgeS002G001082F03LogH4_exact hBridge32
theorem q11EdgeS002G001082F03LogH2_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 2 4 = q11EdgeS002G001082F03LogH2 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH2 = N3.frac (1608536364302028394470580535045906989830822804577363309473192476253008264096) (8032668766333603259493134479957331007781405117705541233491547908443109289855) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F03LogH3 = N3.frac (305477991267892980666253278850595806017158648011175) (2135447201599515811635596900278564426657466803849757) := rfl
  have hInt19 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2135447201599515811635596900278564426657466803849757 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1606533753266720651898626895991466201556281023541108246698309581688621857971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9177929440331224145769 : Int) * (305477991267892980666253278850595806017158648011175 : Int) * (1606533753266720651898626895991466201556281023541108246698309581688621857971 : Int) = (400522207061548514390727810888157654908356207251012554976578912877281225 : Int) * 5266220707514398517583721 * 2135447201599515811635596900278564426657466803849757 := rfl
  have hBridge23 : ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH3) = N3.frac (400522207061548514390727810888157654908356207251012554976578912877281225) (1606533753266720651898626895991466201556281023541108246698309581688621857971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1606533753266720651898626895991466201556281023541108246698309581688621857971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8032668766333603259493134479957331007781405117705541233491547908443109289855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1606533753266720651898626895991466201556281023541108246698309581688621857971 + (400522207061548514390727810888157654908356207251012554976578912877281225 : Int) * 5) * (8032668766333603259493134479957331007781405117705541233491547908443109289855 : Int) = (1608536364302028394470580535045906989830822804577363309473192476253008264096 : Int) * 5 * 1606533753266720651898626895991466201556281023541108246698309581688621857971 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH3)) = N3.frac (1608536364302028394470580535045906989830822804577363309473192476253008264096) (8032668766333603259493134479957331007781405117705541233491547908443109289855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8032668766333603259493134479957331007781405117705541233491547908443109289855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8032668766333603259493134479957331007781405117705541233491547908443109289855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1608536364302028394470580535045906989830822804577363309473192476253008264096 : Int) * 8032668766333603259493134479957331007781405117705541233491547908443109289855 = (1608536364302028394470580535045906989830822804577363309473192476253008264096 : Int) * 8032668766333603259493134479957331007781405117705541233491547908443109289855 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH3)) = q11EdgeS002G001082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 2 3 q11EdgeS002G001082F03LogH3 q11EdgeS002G001082F03LogH2 q11EdgeS002G001082F03LogH3_exact hBridge32
theorem q11EdgeS002G001082F03LogH1_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 1 5 = q11EdgeS002G001082F03LogH1 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH1 = N3.frac (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927) (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F03LogH2 = N3.frac (1608536364302028394470580535045906989830822804577363309473192476253008264096) (8032668766333603259493134479957331007781405117705541233491547908443109289855) := rfl
  have hInt19 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8032668766333603259493134479957331007781405117705541233491547908443109289855 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42301806593870158860708501611589624806037823005872737038372621934828241484190973061719655342818450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9177929440331224145769 : Int) * (1608536364302028394470580535045906989830822804577363309473192476253008264096 : Int) * (42301806593870158860708501611589624806037823005872737038372621934828241484190973061719655342818450455 : Int) = (14763033253770937536531786647361282114192188747460489928862386103843606398962193866431695153009824 : Int) * 5266220707514398517583721 * 8032668766333603259493134479957331007781405117705541233491547908443109289855 := rfl
  have hBridge23 : ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH2) = N3.frac (14763033253770937536531786647361282114192188747460489928862386103843606398962193866431695153009824) (42301806593870158860708501611589624806037823005872737038372621934828241484190973061719655342818450455) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42301806593870158860708501611589624806037823005872737038372621934828241484190973061719655342818450455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42301806593870158860708501611589624806037823005872737038372621934828241484190973061719655342818450455 + (14763033253770937536531786647361282114192188747460489928862386103843606398962193866431695153009824 : Int) * 3) * (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 : Int) = (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927 : Int) * 3 * 42301806593870158860708501611589624806037823005872737038372621934828241484190973061719655342818450455 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH2)) = N3.frac (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927) (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927 : Int) * 126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 = (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927 : Int) * 126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH2)) = q11EdgeS002G001082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 1 4 q11EdgeS002G001082F03LogH2 q11EdgeS002G001082F03LogH1 q11EdgeS002G001082F03LogH2_exact hBridge32
theorem q11EdgeS002G001082F03LogH0_exact : hsum (q11EdgeS002G001082F03LogY ^ 2) 0 6 = q11EdgeS002G001082F03LogH0 := by
  have hBridge1 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt2 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge6 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge8 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G001082F03LogH0 = N3.frac (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676) (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G001082F03LogH1 = N3.frac (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927) (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365) := rfl
  have hInt19 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9177929440331224145769 : Int) * (42346095693631471673318096971531708652380399572115118508159209093139772303387859643318950428277479927 : Int) * (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) = (129549826116554517917949212806094939477796363807253477747278669527812817982228642332771234586877359964879405290306873159621 : Int) * 5266220707514398517583721 * 126905419781610476582125504834768874418113469017618211115117865804484724452572919185158966028455351365 := rfl
  have hBridge23 : ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH1) = N3.frac (129549826116554517917949212806094939477796363807253477747278669527812817982228642332771234586877359964879405290306873159621) (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 + (129549826116554517917949212806094939477796363807253477747278669527812817982228642332771234586877359964879405290306873159621 : Int) * 1) * (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) = (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676 : Int) * 1 * 222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH1)) = N3.frac (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676) (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676 : Int) * 222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 = (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676 : Int) * 222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G001082F03LogY ^ 2) * q11EdgeS002G001082F03LogH1)) = q11EdgeS002G001082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 0 5 q11EdgeS002G001082F03LogH1 q11EdgeS002G001082F03LogH0 q11EdgeS002G001082F03LogH1_exact hBridge32
theorem q11EdgeS002G001082F03LogP0_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F03LogP0 := by
  have hBridge1 : q11EdgeS002G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G001082F03LogP1_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F03LogP1 := by
  have hBridge1 : q11EdgeS002G001082F03LogP1 = N3.frac (9177929440331224145769) (5266220707514398517583721) := rfl
  have hBridge2 : q11EdgeS002G001082F03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt4 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge8 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge10 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9177929440331224145769 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 1 * 5266220707514398517583721 := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogP0 * (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9177929440331224145769 : Int) * 5266220707514398517583721 = (9177929440331224145769 : Int) * 5266220707514398517583721 := rfl
  have hBridge19 : (q11EdgeS002G001082F03LogP0 * (q11EdgeS002G001082F03LogY ^ 2)) = q11EdgeS002G001082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 0 q11EdgeS002G001082F03LogP0 q11EdgeS002G001082F03LogP1 q11EdgeS002G001082F03LogP0_exact hBridge19
theorem q11EdgeS002G001082F03LogP2_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F03LogP2 := by
  have hBridge1 : q11EdgeS002G001082F03LogP2 = N3.frac (84234388811698617277494022513460403760601361) (27733080540253452099163596107513823722824244205841) := rfl
  have hBridge2 : q11EdgeS002G001082F03LogP1 = N3.frac (9177929440331224145769) (5266220707514398517583721) := rfl
  have hBridge3 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt4 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge8 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge10 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge9.trans hBridge8
  have hInt11 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (27733080540253452099163596107513823722824244205841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9177929440331224145769 : Int) * (9177929440331224145769 : Int) * (27733080540253452099163596107513823722824244205841 : Int) = (84234388811698617277494022513460403760601361 : Int) * 5266220707514398517583721 * 5266220707514398517583721 := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogP1 * (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (84234388811698617277494022513460403760601361) (27733080540253452099163596107513823722824244205841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (27733080540253452099163596107513823722824244205841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (27733080540253452099163596107513823722824244205841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (84234388811698617277494022513460403760601361 : Int) * 27733080540253452099163596107513823722824244205841 = (84234388811698617277494022513460403760601361 : Int) * 27733080540253452099163596107513823722824244205841 := rfl
  have hBridge19 : (q11EdgeS002G001082F03LogP1 * (q11EdgeS002G001082F03LogY ^ 2)) = q11EdgeS002G001082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 1 q11EdgeS002G001082F03LogP1 q11EdgeS002G001082F03LogP2 q11EdgeS002G001082F03LogP1_exact hBridge19
theorem q11EdgeS002G001082F03LogP3_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F03LogP3 := by
  have hBridge1 : q11EdgeS002G001082F03LogP3 = N3.frac (773097276963195819396933724151927457984734519765778860974963791609) (146048523024247331990784263271951472868752820321918931518028143789874714361) := rfl
  have hBridge2 : q11EdgeS002G001082F03LogP2 = N3.frac (84234388811698617277494022513460403760601361) (27733080540253452099163596107513823722824244205841) := rfl
  have hBridge3 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt4 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge8 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge10 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge9.trans hBridge8
  have hInt11 : (27733080540253452099163596107513823722824244205841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (146048523024247331990784263271951472868752820321918931518028143789874714361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (84234388811698617277494022513460403760601361 : Int) * (9177929440331224145769 : Int) * (146048523024247331990784263271951472868752820321918931518028143789874714361 : Int) = (773097276963195819396933724151927457984734519765778860974963791609 : Int) * 27733080540253452099163596107513823722824244205841 * 5266220707514398517583721 := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogP2 * (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (773097276963195819396933724151927457984734519765778860974963791609) (146048523024247331990784263271951472868752820321918931518028143789874714361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (146048523024247331990784263271951472868752820321918931518028143789874714361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (146048523024247331990784263271951472868752820321918931518028143789874714361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (773097276963195819396933724151927457984734519765778860974963791609 : Int) * 146048523024247331990784263271951472868752820321918931518028143789874714361 = (773097276963195819396933724151927457984734519765778860974963791609 : Int) * 146048523024247331990784263271951472868752820321918931518028143789874714361 := rfl
  have hBridge19 : (q11EdgeS002G001082F03LogP2 * (q11EdgeS002G001082F03LogY ^ 2)) = q11EdgeS002G001082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 2 q11EdgeS002G001082F03LogP2 q11EdgeS002G001082F03LogP3 q11EdgeS002G001082F03LogP2_exact hBridge19
theorem q11EdgeS002G001082F03LogP4_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F03LogP4 := by
  have hBridge1 : q11EdgeS002G001082F03LogP4 = N3.frac (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321) (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281) := rfl
  have hBridge2 : q11EdgeS002G001082F03LogP3 = N3.frac (773097276963195819396933724151927457984734519765778860974963791609) (146048523024247331990784263271951472868752820321918931518028143789874714361) := rfl
  have hBridge3 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt4 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge8 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge10 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge9.trans hBridge8
  have hInt11 : (146048523024247331990784263271951472868752820321918931518028143789874714361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (773097276963195819396933724151927457984734519765778860974963791609 : Int) * (9177929440331224145769 : Int) * (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 : Int) = (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321 : Int) * 146048523024247331990784263271951472868752820321918931518028143789874714361 * 5266220707514398517583721 := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogP3 * (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321) (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321 : Int) * 769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 = (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321 : Int) * 769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 := rfl
  have hBridge19 : (q11EdgeS002G001082F03LogP3 * (q11EdgeS002G001082F03LogY ^ 2)) = q11EdgeS002G001082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 3 q11EdgeS002G001082F03LogP3 q11EdgeS002G001082F03LogP4 q11EdgeS002G001082F03LogP3_exact hBridge19
theorem q11EdgeS002G001082F03LogP5_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F03LogP5 := by
  have hBridge1 : q11EdgeS002G001082F03LogP5 = N3.frac (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849) (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601) := rfl
  have hBridge2 : q11EdgeS002G001082F03LogP4 = N3.frac (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321) (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281) := rfl
  have hBridge3 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt4 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge8 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge10 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge9.trans hBridge8
  have hInt11 : (769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7095432258480417192486515610354835422902588075788453042223453835127656261331396355052321 : Int) * (9177929440331224145769 : Int) * (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 : Int) = (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849 : Int) * 769123756252184706558336392937993178291596781924958855243138580633240754258017692031266460778517281 * 5266220707514398517583721 := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogP4 * (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849) (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849 : Int) * 4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 = (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849 : Int) * 4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 := rfl
  have hBridge19 : (q11EdgeS002G001082F03LogP4 * (q11EdgeS002G001082F03LogY ^ 2)) = q11EdgeS002G001082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 4 q11EdgeS002G001082F03LogP4 q11EdgeS002G001082F03LogP5 q11EdgeS002G001082F03LogP4_exact hBridge19
theorem q11EdgeS002G001082F03LogP6_exact : (q11EdgeS002G001082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F03LogP6 := by
  have hBridge1 : q11EdgeS002G001082F03LogP6 = N3.frac (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881) (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321) := rfl
  have hBridge2 : q11EdgeS002G001082F03LogP5 = N3.frac (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849) (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601) := rfl
  have hBridge3 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hInt4 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge8 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge10 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge9.trans hBridge8
  have hInt11 : (4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65121376616983289103081121013891300252303577366901285982182515801963455344030721113569945630552405250525779849 : Int) * (9177929440331224145769 : Int) * (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 : Int) = (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881 : Int) * 4050375451816511935720776795148718166155321498559253937814152318566468700834475250867505989643321576226028511557369162782601 * 5266220707514398517583721 := rfl
  have hBridge15 : (q11EdgeS002G001082F03LogP5 * (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881) (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881 : Int) * 21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 = (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881 : Int) * 21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 := rfl
  have hBridge19 : (q11EdgeS002G001082F03LogP5 * (q11EdgeS002G001082F03LogY ^ 2)) = q11EdgeS002G001082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03LogY ^ 2) 5 q11EdgeS002G001082F03LogP5 q11EdgeS002G001082F03LogP6 q11EdgeS002G001082F03LogP5_exact hBridge19
def q11EdgeS002G001082F03LogPositive : QI := ⟨((3902472417905 : Rat) / 1099511627776), ((3902472417907 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F03LogPositive_exact : logPos q11EdgeS002G001082F03LogArgument q11EdgeS002G001082F03LogK = q11EdgeS002G001082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G001082F03LogArgument q11EdgeS002G001082F03LogK q11EdgeS002G001082F03LogDown q11EdgeS002G001082F03LogUp q11EdgeS002G001082F03LogY q11EdgeS002G001082F03LogH0 q11EdgeS002G001082F03LogP6 q11EdgeS002G001082F03LogPositive
    q11EdgeS002G001082F03LogDown_exact q11EdgeS002G001082F03LogUp_exact q11EdgeS002G001082F03LogY_exact q11EdgeS002G001082F03LogH0_exact q11EdgeS002G001082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03LogDown = N3.frac (1195313138413) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F03LogUp = N3.frac (597656569207) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G001082F03LogY = N3.frac (95801510637) (2294824766189) := rfl
  have hBridge7 : q11EdgeS002G001082F03LogH0 = N3.frac (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676) (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055) := rfl
  have hBridge8 : q11EdgeS002G001082F03LogP6 = N3.frac (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881) (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1195313138413 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1195313138412 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G001082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2294824766189 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2294824766188 rfl
  have hInt15 : (0 : Int) * 2294824766189 ≤ (95801510637 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 95801510637 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G001082F03LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (95801510637 : Int) * (222900199676024710982560672945985594078020478784566220057525656190683591363878367440045600664969564052396447540945610826202676 : Int) * (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) = (21354175850252105303070637030732717017514243106183453562271926903452178978347954755881723071870135963846911094434913428604918023131864612 : Int) * 2294824766189 * 222770649849908156464642723733179499138542682420758966579778377521155778545896138797712829430382686692431568135655303953043055 := rfl
  have hBridge21 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0) = N3.frac (21354175850252105303070637030732717017514243106183453562271926903452178978347954755881723071870135963846911094434913428604918023131864612) (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (21354175850252105303070637030732717017514243106183453562271926903452178978347954755881723071870135963846911094434913428604918023131864612 : Int) * (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) = (42708351700504210606141274061465434035028486212366907124543853806904357956695909511763446143740271927693822188869826857209836046263729224 : Int) * 1 * 511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) = N3.frac (42708351700504210606141274061465434035028486212366907124543853806904357956695909511763446143740271927693822188869826857209836046263729224) (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (48949004855842412961881457981563633256676856808947728596021780279147522434320000502222398389932762842958420755852050176024216402276752818007806956229196649528669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (95801510637 : Int) * (597679399647908305388461036292511624039233491641690940777546907976101584556857573041945341115981561287122624851789566428597578808881 : Int) * (48949004855842412961881457981563633256676856808947728596021780279147522434320000502222398389932762842958420755852050176024216402276752818007806956229196649528669 : Int) = (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * 2294824766189 * 21330171077564103048477315633694629824257601624717275640971627540385314470319419616779588164145436401454163701481167140430048772070587632871339638321 := rfl
  have hBridge31 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) = N3.frac (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197) (48949004855842412961881457981563633256676856808947728596021780279147522434320000502222398389932762842958420755852050176024216402276752818007806956229196649528669) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2294824766189 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (95801510637 : Int) * (95801510637 : Int) * (5266220707514398517583721 : Int) = (9177929440331224145769 : Int) * 2294824766189 * 2294824766189 := rfl
  have hBridge36 : (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) = N3.frac (9177929440331224145769) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G001082F03LogY ^ 2) = (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogY) := pow_two q11EdgeS002G001082F03LogY
  have hBridge38 : (q11EdgeS002G001082F03LogY ^ 2) = N3.frac (9177929440331224145769) (5266220707514398517583721) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5266220707514398517583721 - (9177929440331224145769 : Int) * 1) * (5266220707514398517583721 : Int) = (5257042778074067293437952 : Int) * 1 * 5266220707514398517583721 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2)) = N3.frac (5257042778074067293437952) (5266220707514398517583721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (48949004855842412961881457981563633256676856808947728596021780279147522434320000502222398389932762842958420755852050176024216402276752818007806956229196649528669 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5266220707514398517583721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (48863696902056823579199760833942128100844650627188253919809366009367156725602726161593492158976101485413977414073833129961074026426160902997118076625291971657728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5257042778074067293437952 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * 5266220707514398517583721 * (48863696902056823579199760833942128100844650627188253919809366009367156725602726161593492158976101485413977414073833129961074026426160902997118076625291971657728 : Int) = (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * 48949004855842412961881457981563633256676856808947728596021780279147522434320000502222398389932762842958420755852050176024216402276752818007806956229196649528669 * (5257042778074067293437952 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))) = N3.frac (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197) (48863696902056823579199760833942128100844650627188253919809366009367156725602726161593492158976101485413977414073833129961074026426160902997118076625291971657728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (48863696902056823579199760833942128100844650627188253919809366009367156725602726161593492158976101485413977414073833129961074026426160902997118076625291971657728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * (24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 : Int) = (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * 1 * 48863696902056823579199760833942128100844650627188253919809366009367156725602726161593492158976101485413977414073833129961074026426160902997118076625291971657728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2)))) = N3.frac (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197) (24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS002G001082F03LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS002G001082F03LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS002G001082F03LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G001082F03LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((597656569207 : Int) * 1099511627776 - (1195313138413 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS002G001082F03LogUp - q11EdgeS002G001082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1195313138413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1195313138413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1195313138413 : Int) = (1 : Int) * 1099511627776 * (1195313138413 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G001082F03LogUp - q11EdgeS002G001082F03LogDown) / q11EdgeS002G001082F03LogDown) = N3.frac (1) (1195313138413) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((42708351700504210606141274061465434035028486212366907124543853806904357956695909511763446143740271927693822188869826857209836046263729224 : Int) * 24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 - (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * 511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395) * (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) = (112259815935291482522406829496924404198552081819363533490470850347429336120455880565434607396551937431020243442521339298789841146349151732313044189089741550358789 : Int) * 511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 * 24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) = N3.frac (112259815935291482522406829496924404198552081819363533490470850347429336120455880565434607396551937431020243442521339298789841146349151732313044189089741550358789) (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G001082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((112259815935291482522406829496924404198552081819363533490470850347429336120455880565434607396551937431020243442521339298789841146349151732313044189089741550358789 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520) * (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 : Int) = (90968097784086216305293658417742928699190853924123177711645995992845018377725676131365231914908550153403526860662490415100965791133387323840149551467685290336466170094923375409 : Int) * 1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 * 200000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogK : Rat) * L2.lo)) = N3.frac (90968097784086216305293658417742928699190853924123177711645995992845018377725676131365231914908550153403526860662490415100965791133387323840149551467685290336466170094923375409) (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((42708351700504210606141274061465434035028486212366907124543853806904357956695909511763446143740271927693822188869826857209836046263729224 : Int) * 24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 + (57258589362884861573473294385437095393840772254838105255566697155238956094716345715071931044095300994344145555862078696694909047251458911567197 : Int) * 511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395) * (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) = (112259815935291488820851659414259177280614464217444026812955798379620914232792567641719777815349966088932658293004448676645852291177808368753039386750221822750459 : Int) * 511219604455587073102097767336413765332174338104415076001365180210424082902632369121939235365543587041752915102787805528339756125425267395 * 24431848451028411789599880416971064050422325313594126959904683004683578362801363080796746079488050742706988707036916564980537013213080451498559038312645985828864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) = N3.frac (112259815935291488820851659414259177280614464217444026812955798379620914232792567641719777815349966088932658293004448676645852291177808368753039386750221822750459) (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1195313138413 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((112259815935291488820851659414259177280614464217444026812955798379620914232792567641719777815349966088932658293004448676645852291177808368753039386750221822750459 : Int) * 1195313138413 + (1 : Int) * 1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520) * (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) = (112259815936415672619743590224347559324623175463281291380624999984554145797775309572910868389527107465953717524547160052967971000001783922665521791897654841077499 : Int) * 1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 * 1195313138413 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogUp - q11EdgeS002G001082F03LogDown) / q11EdgeS002G001082F03LogDown)) = N3.frac (112259815936415672619743590224347559324623175463281291380624999984554145797775309572910868389527107465953717524547160052967971000001783922665521791897654841077499) (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G001082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((112259815936415672619743590224347559324623175463281291380624999984554145797775309572910868389527107465953717524547160052967971000001783922665521791897654841077499 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520) * (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 : Int) = (90968097784107658529873574781486824580237360057366448595282857586060258753078406249807085343610819609926517645381672137902604427685964995763255273541078357026545167431043554511 : Int) * 1343751664806562648427993422933408522773227892247676982794757565257596809954074969443821034371842790848884378887030411073929535726719424832420747107195529220587520 * 100000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogUp - q11EdgeS002G001082F03LogDown) / q11EdgeS002G001082F03LogDown)) + ((q11EdgeS002G001082F03LogK : Rat) * L2.hi)) = N3.frac (90968097784107658529873574781486824580237360057366448595282857586060258753078406249807085343610819609926517645381672137902604427685964995763255273541078357026545167431043554511) (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (3902472417905 : Int) * 25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 ≤ (90968097784086216305293658417742928699190853924123177711645995992845018377725676131365231914908550153403526860662490415100965791133387323840149551467685290336466170094923375409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19788901005239775799051600094476454262164379074679432382327590464944175449764031577936580019557278915013547814100071771778011568933619134997532089110600900625692929941919760384 rfl
  have hInt114 : (90968097784086216305293658417742928699190853924123177711645995992845018377725676131365231914908550153403526860662490415100965791133387323840149551467685290336466170094923375409 : Int) * 1099511627776 < ((3902472417905 : Int)+1) * 25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5841128001843404598516023481371334029256135837881545225299468808920509798688631260881417614793360253704492249510585177721682029369592550801508650086091169774307070058080239615 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogK : Rat) * L2.lo))) = N3.frac (3902472417905) 1099511627776 := root129_rdn_cert (3902472417905 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((3902472417907 : Int)-1) * 25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 < (90968097784107658529873574781486824580237360057366448595282857586060258753078406249807085343610819609926517645381672137902604427685964995763255273541078357026545167431043554511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17734847249158994299473846271934290890620179628190028006806233826277012894934908937957631792167098620730590838867127258336247035476872231454755845795191701293158854742597697535 rfl
  have hInt118 : (90968097784107658529873574781486824580237360057366448595282857586060258753078406249807085343610819609926517645381672137902604427685964995763255273541078357026545167431043554511 : Int) * 1099511627776 ≤ (3902472417907 : Int) * 25630029007083180397567623575847788291420514912560977607627059273864685248452662838817997634350639168718040063610656949499693598303211685799040739196692070400000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7895181757924186098093777303913497400800335284370949600820825447587672353517753900860365842183540547987449224743529691163446562826339454344284893401500369106841145257402302464 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogUp - q11EdgeS002G001082F03LogDown) / q11EdgeS002G001082F03LogDown)) + ((q11EdgeS002G001082F03LogK : Rat) * L2.hi))) = N3.frac (3902472417907) 1099511627776 := root129_rup_cert (3902472417907 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G001082F03LogPositive.lo = N3.frac (3902472417905) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G001082F03LogPositive.hi = N3.frac (3902472417907) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (3902472417905 : Int) * 1099511627776 = (3902472417905 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) - ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogK : Rat) * L2.lo))) = q11EdgeS002G001082F03LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (3902472417907 : Int) * 1099511627776 = (3902472417907 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogH0)) + ((2 : Rat) * ((q11EdgeS002G001082F03LogY * q11EdgeS002G001082F03LogP6) / ((1 : Rat) - (q11EdgeS002G001082F03LogY ^ 2))))) + ((q11EdgeS002G001082F03LogUp - q11EdgeS002G001082F03LogDown) / q11EdgeS002G001082F03LogDown)) + ((q11EdgeS002G001082F03LogK : Rat) * L2.hi))) = q11EdgeS002G001082F03LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G001082F03LogValue : QI := ⟨((3902472417905 : Rat) / 1099511627776), ((3902472417907 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G001082F03LogValue_exact : logI q11EdgeS002G001082F03LogArgument = q11EdgeS002G001082F03LogValue := by
  refine q11LogI082_exact q11EdgeS002G001082F03LogArgument q11EdgeS002G001082F03LogK q11EdgeS002G001082F03LogPositive q11EdgeS002G001082F03LogValue q11EdgeS002G001082F03LogK_exact q11EdgeS002G001082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03LogArgument = N3.frac (876532547394214955070231433490348084213827561) (25196267012908894844929516528876464025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25196267012908894844929516528876464025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25196267012908894844929516528876464024999999 rfl
  have hInt7 : (0 : Int) * 25196267012908894844929516528876464025000000 < (876532547394214955070231433490348084213827561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 876532547394214955070231433490348084213827560 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G001082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F03LogPositive.lo = N3.frac (3902472417905) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G001082F03LogPositive.hi = N3.frac (3902472417907) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G001082F03LogValue.lo = N3.frac (3902472417905) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G001082F03LogValue.hi = N3.frac (3902472417907) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3902472417905 : Int) * 1099511627776 = (3902472417905 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G001082F03LogPositive.lo = q11EdgeS002G001082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3902472417907 : Int) * 1099511627776 = (3902472417907 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G001082F03LogPositive.hi = q11EdgeS002G001082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G001082F03AtanMagnitude : Rat := ((29597616991249710145581 : Rat) / 716669961350000000000)
def q11EdgeS002G001082F03AtanReduced : Rat := ((716669961350000000000 : Rat) / 29597616991249710145581)
def q11EdgeS002G001082F03AtanRatio : Rat := ((716669961350000000000 : Rat) / 29597616991249710145581)
def q11EdgeS002G001082F03AtanDown : Rat := ((26623324303 : Rat) / 1099511627776)
def q11EdgeS002G001082F03AtanUp : Rat := ((1663957769 : Rat) / 68719476736)
def q11EdgeS002G001082F03AtanIndex : Nat := 0
theorem q11EdgeS002G001082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G001082F03AtanArgument = q11EdgeS002G001082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS002G001082F03AtanArgument = N3.frac (29597616991249710145581) (716669961350000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (0 : Int) * 716669961350000000000 ≤ (29597616991249710145581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29597616991249710145581 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G001082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G001082F03AtanMagnitude = N3.frac (29597616991249710145581) (716669961350000000000) := rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29597616991249710145581 : Int) * 716669961350000000000 = (29597616991249710145581 : Int) * 716669961350000000000 := rfl
  have hBridge11 : q11EdgeS002G001082F03AtanArgument = q11EdgeS002G001082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G001082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS002G001082F03AtanMagnitude = q11EdgeS002G001082F03AtanReduced := by
  have hBridge1 : q11EdgeS002G001082F03AtanMagnitude = N3.frac (29597616991249710145581) (716669961350000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt5 : (1 : Int) * 716669961350000000000 < (29597616991249710145581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28880947029899710145580 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (716669961350000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 716669961350000000000 * (29597616991249710145581 : Int) = (716669961350000000000 : Int) * 1 * (29597616991249710145581 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G001082F03AtanMagnitude) = N3.frac (716669961350000000000) (29597616991249710145581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G001082F03AtanReduced = N3.frac (716669961350000000000) (29597616991249710145581) := rfl
  have hInt14 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (716669961350000000000 : Int) * 29597616991249710145581 = (716669961350000000000 : Int) * 29597616991249710145581 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G001082F03AtanMagnitude) = q11EdgeS002G001082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G001082F03AtanIndex_exact : atIdx q11EdgeS002G001082F03AtanReduced = q11EdgeS002G001082F03AtanIndex := by
  have hBridge1 : q11EdgeS002G001082F03AtanReduced = N3.frac (716669961350000000000) (29597616991249710145581) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (29597616991249710145581 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29597616991249710145580 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (716669961350000000000 : Int) * 8 < (1 : Int) * 29597616991249710145581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 23864257300449710145580 rfl
  have hBridge13 : q11EdgeS002G001082F03AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G001082F03AtanIndex]
theorem q11EdgeS002G001082F03AtanRatio_exact : (q11EdgeS002G001082F03AtanReduced - (q11EdgeS002G001082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS002G001082F03AtanReduced * ((q11EdgeS002G001082F03AtanIndex : Rat) / 4)) = q11EdgeS002G001082F03AtanRatio := by
  have hBridge1 : q11EdgeS002G001082F03AtanReduced = N3.frac (716669961350000000000) (29597616991249710145581) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G001082F03AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G001082F03AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G001082F03AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((716669961350000000000 : Int) * 1 - (0 : Int) * 29597616991249710145581) * (29597616991249710145581 : Int) = (716669961350000000000 : Int) * 29597616991249710145581 * 1 := rfl
  have hBridge16 : (q11EdgeS002G001082F03AtanReduced - ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (716669961350000000000) (29597616991249710145581) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (716669961350000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 29597616991249710145581 * 1 := rfl
  have hBridge22 : (q11EdgeS002G001082F03AtanReduced * ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G001082F03AtanReduced * ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (716669961350000000000 : Int) * 1 * (29597616991249710145581 : Int) = (716669961350000000000 : Int) * 29597616991249710145581 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F03AtanReduced - ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F03AtanReduced * ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (716669961350000000000) (29597616991249710145581) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G001082F03AtanRatio = N3.frac (716669961350000000000) (29597616991249710145581) := rfl
  have hInt35 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (29597616991249710145581 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (716669961350000000000 : Int) * 29597616991249710145581 = (716669961350000000000 : Int) * 29597616991249710145581 := rfl
  have hBridge38 : ((q11EdgeS002G001082F03AtanReduced - ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G001082F03AtanReduced * ((q11EdgeS002G001082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G001082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G001082F03AtanDown_exact : rdn q11EdgeS002G001082F03AtanRatio = q11EdgeS002G001082F03AtanDown := by
  have hBridge1 : q11EdgeS002G001082F03AtanRatio = N3.frac (716669961350000000000) (29597616991249710145581) := rfl
  have hInt2 : 0 < (29597616991249710145581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (26623324303 : Int) * 29597616991249710145581 ≤ (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28077359997047694644957 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 < ((26623324303 : Int)+1) * 29597616991249710145581 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1520256994202015500623 rfl
  have hBridge5 : (rdn q11EdgeS002G001082F03AtanRatio) = N3.frac (26623324303) 1099511627776 := root129_rdn_cert (26623324303 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26623324303 : Int) * 1099511627776 = (26623324303 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G001082F03AtanRatio) = q11EdgeS002G001082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G001082F03AtanUp_exact : rup q11EdgeS002G001082F03AtanRatio = q11EdgeS002G001082F03AtanUp := by
  have hBridge1 : q11EdgeS002G001082F03AtanRatio = N3.frac (716669961350000000000) (29597616991249710145581) := rfl
  have hInt2 : 0 < (29597616991249710145581 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((26623324304 : Int)-1) * 29597616991249710145581 < (716669961350000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28077359997047694644956 rfl
  have hInt4 : (716669961350000000000 : Int) * 1099511627776 ≤ (26623324304 : Int) * 29597616991249710145581 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1520256994202015500624 rfl
  have hBridge5 : (rup q11EdgeS002G001082F03AtanRatio) = N3.frac (26623324304) 1099511627776 := root129_rup_cert (26623324304 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G001082F03AtanUp = N3.frac (1663957769) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (26623324304 : Int) * 68719476736 = (1663957769 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G001082F03AtanRatio) = q11EdgeS002G001082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G001082F03AtanH0 : Rat := ((8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS002G001082F03AtanH1 : Rat := ((2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS002G001082F03AtanH2 : Rat := ((1223912471985170089024716154487834564223989109137445742209033351288283152613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G001082F03AtanH3 : Rat := ((144622713347072660357039924173652875300614762335359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G001082F03AtanH4 : Rat := ((13291804803188436527845655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G001082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G001082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G001082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G001082F03AtanP1 : Rat := ((708801396942710435809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G001082F03AtanP2 : Rat := ((502399420307937762739078144511194709484481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G001082F03AtanP3 : Rat := ((356101410937474212579260345876429346877470018992846229232180129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G001082F03AtanP4 : Rat := ((252405177525751906887246607994949595178159776065932916221182859571450928856779839361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G001082F03AtanP5 : Rat := ((178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G001082F03AtanP6 : Rat := ((126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G001082F03AtanH6_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 6 0 = q11EdgeS002G001082F03AtanH6 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G001082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G001082F03AtanH5_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 5 1 = q11EdgeS002G001082F03AtanH5 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-708801396942710435809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH6)) = q11EdgeS002G001082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F03AtanDown ^ 2) 5 0 q11EdgeS002G001082F03AtanH6 q11EdgeS002G001082F03AtanH5 q11EdgeS002G001082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c795dafc4782dc24 : q11EdgeS002G001082F03AtanH4 = N3.frac (13291804803188436527845655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanH4_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 4 2 = q11EdgeS002G001082F03AtanH4 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH4 = N3.frac (13291804803188436527845655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c795dafc4782dc24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-708801396942710435809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-708801396942710435809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH5) = N3.frac (-708801396942710435809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-708801396942710435809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13291804803188436527845655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH5)) = N3.frac (13291804803188436527845655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13291804803188436527845655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13291804803188436527845655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH5)) = q11EdgeS002G001082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F03AtanDown ^ 2) 4 1 q11EdgeS002G001082F03AtanH5 q11EdgeS002G001082F03AtanH4 q11EdgeS002G001082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_75f01c7923e1a61b : q11EdgeS002G001082F03AtanH3 = N3.frac (144622713347072660357039924173652875300614762335359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanH3_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 3 3 = q11EdgeS002G001082F03AtanH3 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH3 = N3.frac (144622713347072660357039924173652875300614762335359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75f01c7923e1a61b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F03AtanH4 = N3.frac (13291804803188436527845655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c795dafc4782dc24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-708801396942710435809 : Int) * (13291804803188436527845655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-9421249812389792160696323608449092188937059895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH4) = N3.frac (-9421249812389792160696323608449092188937059895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-9421249812389792160696323608449092188937059895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144622713347072660357039924173652875300614762335359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH4)) = N3.frac (144622713347072660357039924173652875300614762335359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144622713347072660357039924173652875300614762335359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144622713347072660357039924173652875300614762335359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH4)) = q11EdgeS002G001082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F03AtanDown ^ 2) 3 2 q11EdgeS002G001082F03AtanH4 q11EdgeS002G001082F03AtanH3 q11EdgeS002G001082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_241c5407b51d46b7 : q11EdgeS002G001082F03AtanH2 = N3.frac (1223912471985170089024716154487834564223989109137445742209033351288283152613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanH2_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 2 4 = q11EdgeS002G001082F03AtanH2 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH2 = N3.frac (1223912471985170089024716154487834564223989109137445742209033351288283152613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_241c5407b51d46b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F03AtanH3 = N3.frac (144622713347072660357039924173652875300614762335359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_75f01c7923e1a61b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-708801396942710435809 : Int) * (144622713347072660357039924173652875300614762335359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-102508781250050275301802705401593448891446279471639153847949241500470431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH3) = N3.frac (-102508781250050275301802705401593448891446279471639153847949241500470431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-102508781250050275301802705401593448891446279471639153847949241500470431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223912471985170089024716154487834564223989109137445742209033351288283152613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH3)) = N3.frac (1223912471985170089024716154487834564223989109137445742209033351288283152613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223912471985170089024716154487834564223989109137445742209033351288283152613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223912471985170089024716154487834564223989109137445742209033351288283152613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH3)) = q11EdgeS002G001082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F03AtanDown ^ 2) 2 3 q11EdgeS002G001082F03AtanH3 q11EdgeS002G001082F03AtanH2 q11EdgeS002G001082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4c8709b2bf52f70f : q11EdgeS002G001082F03AtanH1 = N3.frac (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanH1_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 1 5 = q11EdgeS002G001082F03AtanH1 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH1 = N3.frac (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c8709b2bf52f70f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F03AtanH2 = N3.frac (1223912471985170089024716154487834564223989109137445742209033351288283152613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_241c5407b51d46b7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-708801396942710435809 : Int) * (1223912471985170089024716154487834564223989109137445742209033351288283152613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-867510869878694510255373286814210297908764230473708270919450102922662793984968650143193687118917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH2) = N3.frac (-867510869878694510255373286814210297908764230473708270919450102922662793984968650143193687118917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-867510869878694510255373286814210297908764230473708270919450102922662793984968650143193687118917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH2)) = N3.frac (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH2)) = q11EdgeS002G001082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F03AtanDown ^ 2) 1 4 q11EdgeS002G001082F03AtanH2 q11EdgeS002G001082F03AtanH1 q11EdgeS002G001082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_27fdc8a2d45a03e6 : q11EdgeS002G001082F03AtanH0 = N3.frac (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanH0_exact : hsum (-q11EdgeS002G001082F03AtanDown ^ 2) 0 6 = q11EdgeS002G001082F03AtanH0 := by
  have hBridge1 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge8 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (-708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G001082F03AtanH0 = N3.frac (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27fdc8a2d45a03e6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G001082F03AtanH1 = N3.frac (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4c8709b2bf52f70f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-708801396942710435809 : Int) * (2466197515618772450655994697339018482068214959091460241017913606931741120482654866626378016724626363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1748044244207227851571356218502009494426610896082942486263797216100806897075242758256340094420814103394452357406420632667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH1) = N3.frac (-1748044244207227851571356218502009494426610896082942486263797216100806897075242758256340094420814103394452357406420632667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1748044244207227851571356218502009494426610896082942486263797216100806897075242758256340094420814103394452357406420632667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH1)) = N3.frac (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G001082F03AtanDown ^ 2)) * q11EdgeS002G001082F03AtanH1)) = q11EdgeS002G001082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G001082F03AtanDown ^ 2) 0 5 q11EdgeS002G001082F03AtanH1 q11EdgeS002G001082F03AtanH0 q11EdgeS002G001082F03AtanH1_exact hBridge33
theorem q11EdgeS002G001082F03AtanP0_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G001082F03AtanP0 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G001082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c390295e2570fc90 : q11EdgeS002G001082F03AtanP1 = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanP1_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G001082F03AtanP1 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP1 = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c390295e2570fc90
  have hBridge2 : q11EdgeS002G001082F03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge10 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (708801396942710435809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03AtanP0 * (q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (708801396942710435809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (708801396942710435809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F03AtanP0 * (q11EdgeS002G001082F03AtanDown ^ 2)) = q11EdgeS002G001082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03AtanDown ^ 2) 0 q11EdgeS002G001082F03AtanP0 q11EdgeS002G001082F03AtanP1 q11EdgeS002G001082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3241e736204ef10f : q11EdgeS002G001082F03AtanP2 = N3.frac (502399420307937762739078144511194709484481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanP2_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G001082F03AtanP2 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP2 = N3.frac (502399420307937762739078144511194709484481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3241e736204ef10f
  have hBridge2 : q11EdgeS002G001082F03AtanP1 = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c390295e2570fc90
  have hBridge3 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge10 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (708801396942710435809 : Int) * (708801396942710435809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (502399420307937762739078144511194709484481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03AtanP1 * (q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (502399420307937762739078144511194709484481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (502399420307937762739078144511194709484481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (502399420307937762739078144511194709484481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F03AtanP1 * (q11EdgeS002G001082F03AtanDown ^ 2)) = q11EdgeS002G001082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03AtanDown ^ 2) 1 q11EdgeS002G001082F03AtanP1 q11EdgeS002G001082F03AtanP2 q11EdgeS002G001082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_61e387d3eaa7fe15 : q11EdgeS002G001082F03AtanP3 = N3.frac (356101410937474212579260345876429346877470018992846229232180129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanP3_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G001082F03AtanP3 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP3 = N3.frac (356101410937474212579260345876429346877470018992846229232180129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61e387d3eaa7fe15
  have hBridge2 : q11EdgeS002G001082F03AtanP2 = N3.frac (502399420307937762739078144511194709484481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3241e736204ef10f
  have hBridge3 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge10 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (502399420307937762739078144511194709484481 : Int) * (708801396942710435809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (356101410937474212579260345876429346877470018992846229232180129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03AtanP2 * (q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (356101410937474212579260345876429346877470018992846229232180129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (356101410937474212579260345876429346877470018992846229232180129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (356101410937474212579260345876429346877470018992846229232180129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F03AtanP2 * (q11EdgeS002G001082F03AtanDown ^ 2)) = q11EdgeS002G001082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03AtanDown ^ 2) 2 q11EdgeS002G001082F03AtanP2 q11EdgeS002G001082F03AtanP3 q11EdgeS002G001082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_fb17de78a434876c : q11EdgeS002G001082F03AtanP4 = N3.frac (252405177525751906887246607994949595178159776065932916221182859571450928856779839361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanP4_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G001082F03AtanP4 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP4 = N3.frac (252405177525751906887246607994949595178159776065932916221182859571450928856779839361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb17de78a434876c
  have hBridge2 : q11EdgeS002G001082F03AtanP3 = N3.frac (356101410937474212579260345876429346877470018992846229232180129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_61e387d3eaa7fe15
  have hBridge3 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge10 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (356101410937474212579260345876429346877470018992846229232180129 : Int) * (708801396942710435809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (252405177525751906887246607994949595178159776065932916221182859571450928856779839361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03AtanP3 * (q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (252405177525751906887246607994949595178159776065932916221182859571450928856779839361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (252405177525751906887246607994949595178159776065932916221182859571450928856779839361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (252405177525751906887246607994949595178159776065932916221182859571450928856779839361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F03AtanP3 * (q11EdgeS002G001082F03AtanDown ^ 2)) = q11EdgeS002G001082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03AtanDown ^ 2) 3 q11EdgeS002G001082F03AtanP3 q11EdgeS002G001082F03AtanP4 q11EdgeS002G001082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8fa32880a212d76c : q11EdgeS002G001082F03AtanP5 = N3.frac (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanP5_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G001082F03AtanP5 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP5 = N3.frac (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fa32880a212d76c
  have hBridge2 : q11EdgeS002G001082F03AtanP4 = N3.frac (252405177525751906887246607994949595178159776065932916221182859571450928856779839361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb17de78a434876c
  have hBridge3 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge10 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (252405177525751906887246607994949595178159776065932916221182859571450928856779839361 : Int) * (708801396942710435809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03AtanP4 * (q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F03AtanP4 * (q11EdgeS002G001082F03AtanDown ^ 2)) = q11EdgeS002G001082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03AtanDown ^ 2) 4 q11EdgeS002G001082F03AtanP4 q11EdgeS002G001082F03AtanP5 q11EdgeS002G001082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d135973a737361b7 : q11EdgeS002G001082F03AtanP6 = N3.frac (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanP6_exact : (q11EdgeS002G001082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G001082F03AtanP6 := by
  have hBridge1 : q11EdgeS002G001082F03AtanP6 = N3.frac (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d135973a737361b7
  have hBridge2 : q11EdgeS002G001082F03AtanP5 = N3.frac (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8fa32880a212d76c
  have hBridge3 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (26623324303 : Int) * (26623324303 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (708801396942710435809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G001082F03AtanDown ^ 2) = (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanDown) := pow_two q11EdgeS002G001082F03AtanDown
  have hBridge10 : (q11EdgeS002G001082F03AtanDown ^ 2) = N3.frac (708801396942710435809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (178905142425825772457092002805174072458890434527971766553674922604545959103265586320765324464373322078049 : Int) * (708801396942710435809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G001082F03AtanP5 * (q11EdgeS002G001082F03AtanDown ^ 2)) = N3.frac (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G001082F03AtanP5 * (q11EdgeS002G001082F03AtanDown ^ 2)) = q11EdgeS002G001082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G001082F03AtanDown ^ 2) 5 q11EdgeS002G001082F03AtanP5 q11EdgeS002G001082F03AtanP6 q11EdgeS002G001082F03AtanP5_exact hBridge19
def q11EdgeS002G001082F03AtanSeries : QI := ⟨((3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Rat) / (45045 * 2 ^ 520)), ((3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G001082F03AtanShifted : QI := ⟨((3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Rat) / (45045 * 2 ^ 520)), ((3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS002G001082F03AtanPositive : QI := ⟨((4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G001082F03AtanValue : QI := ⟨((850245351595 : Rat) / 549755813888), ((212561337899 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_45d6f8dc6125118f : q11EdgeS002G001082F03AtanSeries.lo = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2d1a88a22692aba : q11EdgeS002G001082F03AtanSeries.hi = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanSeries_exact : atser q11EdgeS002G001082F03AtanRatio = q11EdgeS002G001082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G001082F03AtanRatio q11EdgeS002G001082F03AtanDown q11EdgeS002G001082F03AtanUp q11EdgeS002G001082F03AtanH0 q11EdgeS002G001082F03AtanP6 q11EdgeS002G001082F03AtanSeries
    q11EdgeS002G001082F03AtanDown_exact q11EdgeS002G001082F03AtanUp_exact q11EdgeS002G001082F03AtanH0_exact q11EdgeS002G001082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03AtanDown = N3.frac (26623324303) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G001082F03AtanUp = N3.frac (1663957769) (68719476736) := rfl
  have hBridge6 : q11EdgeS002G001082F03AtanH0 = N3.frac (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_27fdc8a2d45a03e6
  have hBridge7 : q11EdgeS002G001082F03AtanP6 = N3.frac (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d135973a737361b7
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (26623324303 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26623324303 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G001082F03AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (26623324303 : Int) * (8945747783326931035306188574771934135058003961257176529471970873197243203391279496633464809021256771822010038528163643915173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (238165544368356261226672201329026566740205041176408458330252317905700296289448623440987330333110879056852245449056825491007863401349419 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanH0) = N3.frac (238165544368356261226672201329026566740205041176408458330252317905700296289448623440987330333110879056852245449056825491007863401349419) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (26623324303 : Int) * (126808214871659878755086591098472569299140992972300934952276539320956628037599422213726357484261350846303416106674694302456641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) = N3.frac (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) / (13 : Rat)) = N3.frac (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((238165544368356261226672201329026566740205041176408458330252317905700296289448623440987330333110879056852245449056825491007863401349419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanH0) - ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) / (13 : Rat))) = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((238165544368356261226672201329026566740205041176408458330252317905700296289448623440987330333110879056852245449056825491007863401349419 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3376056228812708476010330225661388220400672075223011687344566134480359712442351895201458993402401161989999355744754029337689522939046223 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3743018187083232495967131674563277802563623811458546760696146259894071647345358487670704632849241481002049479097254648231892918107404693619978693995579828215367 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanH0) + ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) / (13 : Rat))) = N3.frac (3743018187083232495967131674563277802563623811458546760696146259894071647345358487670704632849241481002049479097254648231892918107404693619978693995579828215367) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1663957769 : Int) * 1099511627776 - (26623324303 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G001082F03AtanUp - q11EdgeS002G001082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3743018187083232495967131674563277802563623811458546760696146259894071647345358487670704632849241481002049479097254648231892918107404693619978693995579828215367 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanH0) + ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F03AtanUp - q11EdgeS002G001082F03AtanDown)) = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G001082F03AtanSeries.lo = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45d6f8dc6125118f
  have hBridge52 : q11EdgeS002G001082F03AtanSeries.hi = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2d1a88a22692aba
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanH0) - ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) / (13 : Rat))) = q11EdgeS002G001082F03AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanH0) + ((q11EdgeS002G001082F03AtanDown * q11EdgeS002G001082F03AtanP6) / (13 : Rat))) + (q11EdgeS002G001082F03AtanUp - q11EdgeS002G001082F03AtanDown)) = q11EdgeS002G001082F03AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_667409137fdae660 : q11EdgeS002G001082F03AtanShifted.lo = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_dfd2b6f8ab4da454 : q11EdgeS002G001082F03AtanShifted.hi = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanShifted_exact : atanS q11EdgeS002G001082F03AtanReduced = q11EdgeS002G001082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G001082F03AtanReduced q11EdgeS002G001082F03AtanRatio q11EdgeS002G001082F03AtanIndex q11EdgeS002G001082F03AtanSeries q11EdgeS002G001082F03AtanShifted
    q11EdgeS002G001082F03AtanIndex_exact q11EdgeS002G001082F03AtanRatio_exact q11EdgeS002G001082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03AtanSeries.lo = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_45d6f8dc6125118f
  have hBridge5 : q11EdgeS002G001082F03AtanSeries.hi = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2d1a88a22692aba
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G001082F03AtanSeries.lo) = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G001082F03AtanSeries.hi) = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G001082F03AtanShifted.lo = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_667409137fdae660
  have hBridge17 : q11EdgeS002G001082F03AtanShifted.hi = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfd2b6f8ab4da454
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G001082F03AtanSeries.lo) = q11EdgeS002G001082F03AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G001082F03AtanSeries.hi) = q11EdgeS002G001082F03AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G001082F03AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_996ced218ab45f8f : q11EdgeS002G001082F03AtanPositive.lo = N3.frac (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_af100a5d7d1874a9 : q11EdgeS002G001082F03AtanPositive.hi = N3.frac (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G001082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G001082F03AtanPositive_exact : atanP q11EdgeS002G001082F03AtanMagnitude = q11EdgeS002G001082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G001082F03AtanMagnitude q11EdgeS002G001082F03AtanReduced q11EdgeS002G001082F03AtanShifted q11EdgeS002G001082F03AtanPositive
    q11EdgeS002G001082F03AtanReduced_exact q11EdgeS002G001082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03AtanMagnitude = N3.frac (29597616991249710145581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (1 : Int) * 716669961350000000000 < (29597616991249710145581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28880947029899710145580 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G001082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G001082F03AtanShifted.lo = N3.frac (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_667409137fdae660
  have hBridge24 : q11EdgeS002G001082F03AtanShifted.hi = N3.frac (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_dfd2b6f8ab4da454
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3743018187223851659416115544625861849779656987700992364032489885384522372591683357645840975207560669414544474938149052344256679435730147684452234807201669193287 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F03AtanShifted.hi) = N3.frac (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (3743018187083232495943735604897605732824872222994713340328769602412776176352060644358755740042015982368303368272976008179302222572093548196668505601612237889977 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F03AtanShifted.lo) = N3.frac (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G001082F03AtanPositive.lo = N3.frac (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_996ced218ab45f8f
  have hBridge46 : q11EdgeS002G001082F03AtanPositive.hi = N3.frac (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af100a5d7d1874a9
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G001082F03AtanShifted.hi) = q11EdgeS002G001082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G001082F03AtanShifted.lo) = q11EdgeS002G001082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G001082F03AtanValue_exact : atanI q11EdgeS002G001082F03AtanArgument = q11EdgeS002G001082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G001082F03AtanArgument q11EdgeS002G001082F03AtanMagnitude q11EdgeS002G001082F03AtanPositive q11EdgeS002G001082F03AtanValue
    q11EdgeS002G001082F03AtanMagnitude_exact q11EdgeS002G001082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03AtanArgument = N3.frac (29597616991249710145581) (716669961350000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (716669961350000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 716669961349999999999 rfl
  have hInt7 : (0 : Int) * 716669961350000000000 ≤ (29597616991249710145581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29597616991249710145581 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G001082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G001082F03AtanPositive.lo = N3.frac (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_996ced218ab45f8f
  have hBridge10 : q11EdgeS002G001082F03AtanPositive.hi = N3.frac (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_af100a5d7d1874a9
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1700490703190 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 963887451626101084396736228982762872683921478765041317108526787952424207014329621671730017137932369240915687427666274484858538375040715451095139093607757760112748749737951232 rfl
  have hInt13 : (4560882189472162029819817351812363027075819252687718312446687746512339395104829670776584147013588144785125578308813076227164238335863309269934467568498225546049145353899905557 : Int) * 1099511627776 < ((1700490703190 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1985110147027533126298146368889221203548051340515155751736970405565382730166641684822608009038474685936318126302852593487345288047147435150648531411661080639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G001082F03AtanPositive.lo) = N3.frac (1700490703190) 1099511627776 := root129_rdn_cert (1700490703190 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1700490703192 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 963887468329037977327633838046443151482177557290728772523451162839672575451749971864089395727206623758472765688828091276502828508892105116533597313641735865878453218101428223 rfl
  have hInt17 : (4560882189474844127526525152987093602703779153895505490817801992226701237768691073852462618710554568377042479977345659373017953044767761357594096037568803584353540891484843499 : Int) * 1099511627776 ≤ (1700490703192 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1985110130324596233367248759825540924749795261989468296322046030678134361729221334630248630449200431418761048041690776695700997913296045485210073191627102534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G001082F03AtanPositive.hi) = N3.frac (1700490703192) 1099511627776 := root129_rup_cert (1700490703192 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G001082F03AtanValue.lo = N3.frac (850245351595) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G001082F03AtanValue.hi = N3.frac (212561337899) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1700490703190 : Int) * 549755813888 = (850245351595 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G001082F03AtanPositive.lo) = q11EdgeS002G001082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1700490703192 : Int) * 137438953472 = (212561337899 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G001082F03AtanPositive.hi) = q11EdgeS002G001082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G001082F03 : EV := ⟨⟨((5264915526819 : Rat) / 1099511627776), ((2632457763413 : Rat) / 549755813888)⟩, ⟨((3902472417905 : Rat) / 2199023255552), ((3902472417907 : Rat) / 2199023255552)⟩, ⟨((850245351595 : Rat) / 549755813888), ((212561337899 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS002G001082F03AtU_exact : edge q11EdgeS002G001082F03U q11EdgeS002G001082Y = q11EdgeS002G001082F03 := by
  refine q11Edge082_exact q11EdgeS002G001082F03U q11EdgeS002G001082Y q11EdgeS002G001082F03LogArgument q11EdgeS002G001082F03AtanArgument q11EdgeS002G001082F03LogValue q11EdgeS002G001082F03AtanValue q11EdgeS002G001082F03
    q11EdgeS002G001082F03LogArgument_exact q11EdgeS002G001082F03AtanArgument_exact q11EdgeS002G001082F03LogValue_exact q11EdgeS002G001082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G001082F03U = N3.frac (29597616991249710145581) (5019588331019675845000) := rfl
  have hBridge5 : q11EdgeS002G001082Y = N3.frac (143333992270000000) (1003917666203935169) := rfl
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
  have hInt17 : 0 < (5019588331019675845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5019588331019675844999 rfl
  have hInt18 : (0 : Int) * 5019588331019675845000 ≤ (29597616991249710145581 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29597616991249710145581 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G001082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1003917666203935169 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1003917666203935168 rfl
  have hInt22 : (0 : Int) * 1003917666203935169 ≤ (143333992270000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143333992270000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G001082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G001082F03LogValue.lo = N3.frac (3902472417905) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G001082F03LogValue.hi = N3.frac (3902472417907) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (3902472417905 : Int) * (2199023255552 : Int) = (3902472417905 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) = N3.frac (3902472417905) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (3902472417907 : Int) * (2199023255552 : Int) = (3902472417907 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) = N3.frac (3902472417907) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G001082F03AtanValue.lo = N3.frac (850245351595) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G001082F03AtanValue.hi = N3.frac (212561337899) (137438953472) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((3902472417905 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703449162353 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) - (1 : Rat)) = N3.frac (1703449162353) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (29597616991249710145581 : Int) * (1703449162353 : Int) * (11038191473209717804439636541440000 : Int) = (50418035871389238878144000134512093 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) - (1 : Rat))) = N3.frac (50418035871389238878144000134512093) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (143333992270000000 : Int) * (850245351595 : Int) * (4311793544222546017359233024 : Int) = (952102036352509079458203125 : Int) * 1003917666203935169 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.lo) = N3.frac (952102036352509079458203125) (4311793544222546017359233024) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4311793544222546017359233024 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11038191473209717804439636541440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((50418035871389238878144000134512093 : Int) * 4311793544222546017359233024 + (952102036352509079458203125 : Int) * 11038191473209717804439636541440000) * (11038191473209717804439636541440000 : Int) = (52855417084451662121557000134512093 : Int) * 11038191473209717804439636541440000 * 4311793544222546017359233024 := rfl
  have hBridge57 : ((q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.lo)) = N3.frac (52855417084451662121557000134512093) (11038191473209717804439636541440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((3902472417907 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1703449162355 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) - (1 : Rat)) = N3.frac (1703449162355) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5019588331019675845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2207638294641943560887927308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (29597616991249710145581 : Int) * (1703449162355 : Int) * (2207638294641943560887927308288000 : Int) = (10083607174289686822425299910960651 : Int) * 5019588331019675845000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) - (1 : Rat))) = N3.frac (10083607174289686822425299910960651) (2207638294641943560887927308288000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1003917666203935169 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077948386055636504339808256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (143333992270000000 : Int) * (212561337899 : Int) * (1077948386055636504339808256 : Int) = (238025509088407219068203125 : Int) * 1003917666203935169 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.hi) = N3.frac (238025509088407219068203125) (1077948386055636504339808256) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2207638294641943560887927308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077948386055636504339808256 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2207638294641943560887927308288000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((10083607174289686822425299910960651 : Int) * 1077948386055636504339808256 + (238025509088407219068203125 : Int) * 2207638294641943560887927308288000) * (2207638294641943560887927308288000 : Int) = (10571083416902744807076979910960651 : Int) * 2207638294641943560887927308288000 * 1077948386055636504339808256 := rfl
  have hBridge77 : ((q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.hi)) = N3.frac (10571083416902744807076979910960651) (2207638294641943560887927308288000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11038191473209717804439636541440000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (5264915526819 : Int) * 11038191473209717804439636541440000 ≤ (52855417084451662121557000134512093 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1911940430265758804381605107335168 rfl
  have hInt80 : (52855417084451662121557000134512093 : Int) * 1099511627776 < ((5264915526819 : Int)+1) * 11038191473209717804439636541440000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9126251042943959000058031434104831 rfl
  have hBridge81 : (rdn ((q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.lo))) = N3.frac (5264915526819) 1099511627776 := root129_rdn_cert (5264915526819 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2207638294641943560887927308288000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((5264915526826 : Int)-1) * 2207638294641943560887927308288000 < (10571083416902744807076979910960651 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 784117497362997340977216069042175 rfl
  have hInt84 : (10571083416902744807076979910960651 : Int) * 1099511627776 ≤ (5264915526826 : Int) * 2207638294641943560887927308288000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1423520797278946219910711239245824 rfl
  have hBridge85 : (rup ((q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.hi))) = N3.frac (5264915526826) 1099511627776 := root129_rup_cert (5264915526826 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G001082F03.g.lo = N3.frac (5264915526819) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (5264915526819 : Int) * 1099511627776 = (5264915526819 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.lo))) = q11EdgeS002G001082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G001082F03.g.hi = N3.frac (2632457763413) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5264915526826 : Int) * 549755813888 = (2632457763413 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G001082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS002G001082Y * q11EdgeS002G001082F03AtanValue.hi))) = q11EdgeS002G001082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G001082F03.l.lo = N3.frac (3902472417905) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (3902472417905 : Int) * 2199023255552 = (3902472417905 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.lo) = q11EdgeS002G001082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G001082F03.l.hi = N3.frac (3902472417907) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (3902472417907 : Int) * 2199023255552 = (3902472417907 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G001082F03LogValue.hi) = q11EdgeS002G001082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G001082F03.a.lo = N3.frac (850245351595) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (850245351595 : Int) * 549755813888 = (850245351595 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G001082F03AtanValue.lo = q11EdgeS002G001082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G001082F03.a.hi = N3.frac (212561337899) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (212561337899 : Int) * 137438953472 = (212561337899 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS002G001082F03AtanValue.hi = q11EdgeS002G001082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G001082F03_exact : edge (q11EdgeS002G001082X + frequencyEdge 3) q11EdgeS002G001082Y = q11EdgeS002G001082F03 := by
  rw [q11EdgeS002G001082F03U_exact]
  exact q11EdgeS002G001082F03AtU_exact

end Li2Lean.P0.Q11Data
end
