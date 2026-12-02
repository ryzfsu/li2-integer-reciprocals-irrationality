/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G035.Coordinates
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
def q11EdgeS000G035082F00U : Rat := ((145332973019190628629 : Rat) / 50037086961665605000)
def q11EdgeS000G035082F00LogArgument : Rat := ((21131397433380321184176248261176194419641 : Rat) / 2503710071609286086054795840016025000000)
def q11EdgeS000G035082F00AtanArgument : Rat := ((145332973019190628629 : Rat) / 3118394905000000000)
theorem q11EdgeS000G035082F00U_exact : q11EdgeS000G035082X + frequencyEdge 0 = q11EdgeS000G035082F00U := by
  have hBridge1 : q11EdgeS000G035082X = N3.frac (120314429538357826129) (50037086961665605000) := rfl
  have hBridge2 : frequencyEdge 0 = N3.frac (1) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, Nat.cast_one, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((120314429538357826129 : Int) * 2 + (1 : Int) * 50037086961665605000) * (50037086961665605000 : Int) = (145332973019190628629 : Int) * 50037086961665605000 * 2 := rfl
  have hBridge7 : (q11EdgeS000G035082X + frequencyEdge 0) = N3.frac (145332973019190628629) (50037086961665605000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G035082F00U = N3.frac (145332973019190628629) (50037086961665605000) := rfl
  have hInt9 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (145332973019190628629 : Int) * 50037086961665605000 = (145332973019190628629 : Int) * 50037086961665605000 := rfl
  have hBridge12 : (q11EdgeS000G035082X + frequencyEdge 0) = q11EdgeS000G035082F00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G035082F00LogArgument_exact : q11EdgeS000G035082F00U ^ 2 + q11EdgeS000G035082Y ^ 2 = q11EdgeS000G035082F00LogArgument := by
  have hBridge1 : q11EdgeS000G035082F00U = N3.frac (145332973019190628629) (50037086961665605000) := rfl
  have hInt2 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (145332973019190628629 : Int) * (145332973019190628629 : Int) * (2503710071609286086054795840016025000000 : Int) = (21121673046596791225151248261176194419641 : Int) * 50037086961665605000 * 50037086961665605000 := rfl
  have hBridge6 : (q11EdgeS000G035082F00U * q11EdgeS000G035082F00U) = N3.frac (21121673046596791225151248261176194419641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00U ^ 2) = (q11EdgeS000G035082F00U * q11EdgeS000G035082F00U) := pow_two q11EdgeS000G035082F00U
  have hBridge8 : (q11EdgeS000G035082F00U ^ 2) = N3.frac (21121673046596791225151248261176194419641) (2503710071609286086054795840016025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt10 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (623678981000000 : Int) * (623678981000000 : Int) * (100148402864371443442191833600641 : Int) = (388975471341198361000000000000 : Int) * 10007417392333121 * 10007417392333121 := rfl
  have hBridge14 : (q11EdgeS000G035082Y * q11EdgeS000G035082Y) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G035082Y ^ 2) = (q11EdgeS000G035082Y * q11EdgeS000G035082Y) := pow_two q11EdgeS000G035082Y
  have hBridge16 : (q11EdgeS000G035082Y ^ 2) = N3.frac (388975471341198361000000000000) (100148402864371443442191833600641) := hBridge15.trans hBridge14
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (100148402864371443442191833600641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((21121673046596791225151248261176194419641 : Int) * 100148402864371443442191833600641 + (388975471341198361000000000000 : Int) * 2503710071609286086054795840016025000000) * (2503710071609286086054795840016025000000 : Int) = (21131397433380321184176248261176194419641 : Int) * 2503710071609286086054795840016025000000 * 100148402864371443442191833600641 := rfl
  have hBridge21 : ((q11EdgeS000G035082F00U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = N3.frac (21131397433380321184176248261176194419641) (2503710071609286086054795840016025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G035082F00LogArgument = N3.frac (21131397433380321184176248261176194419641) (2503710071609286086054795840016025000000) := rfl
  have hInt23 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21131397433380321184176248261176194419641 : Int) * 2503710071609286086054795840016025000000 = (21131397433380321184176248261176194419641 : Int) * 2503710071609286086054795840016025000000 := rfl
  have hBridge26 : ((q11EdgeS000G035082F00U ^ 2) + (q11EdgeS000G035082Y ^ 2)) = q11EdgeS000G035082F00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G035082F00AtanArgument_exact : q11EdgeS000G035082F00U / q11EdgeS000G035082Y = q11EdgeS000G035082F00AtanArgument := by
  have hBridge1 : q11EdgeS000G035082F00U = N3.frac (145332973019190628629) (50037086961665605000) := rfl
  have hBridge2 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
  have hInt3 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (623678981000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (145332973019190628629 : Int) * 10007417392333121 * (3118394905000000000 : Int) = (145332973019190628629 : Int) * 50037086961665605000 * (623678981000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G035082F00U / q11EdgeS000G035082Y) = N3.frac (145332973019190628629) (3118394905000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G035082F00AtanArgument = N3.frac (145332973019190628629) (3118394905000000000) := rfl
  have hInt10 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (145332973019190628629 : Int) * 3118394905000000000 = (145332973019190628629 : Int) * 3118394905000000000 := rfl
  have hBridge13 : (q11EdgeS000G035082F00U / q11EdgeS000G035082Y) = q11EdgeS000G035082F00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G035082F00LogK : Int := 3
def q11EdgeS000G035082F00LogDown : Rat := ((579994700979 : Rat) / 549755813888)
def q11EdgeS000G035082F00LogUp : Rat := ((1159989401959 : Rat) / 1099511627776)
def q11EdgeS000G035082F00LogY : Rat := ((30238887091 : Rat) / 1129750514867)
theorem q11EdgeS000G035082F00LogK_exact : logRed q11EdgeS000G035082F00LogArgument = q11EdgeS000G035082F00LogK := by
  have hBridge1 : q11EdgeS000G035082F00LogArgument = N3.frac (21131397433380321184176248261176194419641) (2503710071609286086054795840016025000000) := rfl
  have hInt2 : (2503710071609286086054795840016025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-620486447108330092710901806295871274039 : Int) * 21131397433380321184176248261176194419641 + (5236926537362422288811135571231494192995 : Int) * 2503710071609286086054795840016025000000 = 1 := rfl
  have hBridge4 : q11EdgeS000G035082F00LogArgument.num = (21131397433380321184176248261176194419641 : Int) ∧ q11EdgeS000G035082F00LogArgument.den = (2503710071609286086054795840016025000000 : Nat) := N3.canonical hInt2 (-620486447108330092710901806295871274039) (5236926537362422288811135571231494192995) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 133 ≤ 21131397433380321184176248261176194419641 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (21131397433380321184176248261176194419641 : Nat) < 2 ^ (133 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 21131397433380321184176248261176194419641 = 133 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 2503710071609286086054795840016025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (2503710071609286086054795840016025000000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 2503710071609286086054795840016025000000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt13 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21131397433380321184176248261176194419641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (21131397433380321184176248261176194419641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge22 : (q11EdgeS000G035082F00LogArgument / pow2z (3 : Int)) = N3.frac (21131397433380321184176248261176194419641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (20029680572874288688438366720128200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20029680572874288688438366720128199999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (21131397433380321184176248261176194419641 : Int) * 3 ≤ (4 : Int) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 16724529991356191201224722096984216741077 rfl
  have hBridge42 : (q11EdgeS000G035082F00LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (20029680572874288688438366720128200000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 20029680572874288688438366720128199999999 rfl
  have hInt45 : (2 : Int) * 20029680572874288688438366720128200000000 ≤ (21131397433380321184176248261176194419641 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 23334831154392386175652011343272183258923 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G035082F00LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (133 : Int) - 130 = 3 := rfl
  have he : (Nat.log2 q11EdgeS000G035082F00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G035082F00LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 21131397433380321184176248261176194419641 : Int) - (Nat.log2 2503710071609286086054795840016025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G035082F00LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS000G035082F00LogDown_exact : rdn (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK) = q11EdgeS000G035082F00LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogArgument = N3.frac (21131397433380321184176248261176194419641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21131397433380321184176248261176194419641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (21131397433380321184176248261176194419641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK) = N3.frac (21131397433380321184176248261176194419641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20029680572874288688438366720128200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1159989401958 : Int) * 20029680572874288688438366720128200000000 ≤ (21131397433380321184176248261176194419641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19368490483057418698726431589507935548416 rfl
  have hInt18 : (21131397433380321184176248261176194419641 : Int) * 1099511627776 < ((1159989401958 : Int)+1) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 661190089816869989711935130620264451583 rfl
  have hBridge19 : (rdn (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK)) = N3.frac (1159989401958) 1099511627776 := root129_rdn_cert (1159989401958 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F00LogDown = N3.frac (579994700979) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159989401958 : Int) * 549755813888 = (579994700979 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK)) = q11EdgeS000G035082F00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F00LogUp_exact : rup (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK) = q11EdgeS000G035082F00LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G035082F00LogK = pow2z (3 : Int) := by simp only [q11EdgeS000G035082F00LogK]
  have hBridge8 : pow2z q11EdgeS000G035082F00LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogArgument = N3.frac (21131397433380321184176248261176194419641) (2503710071609286086054795840016025000000) := rfl
  have hInt10 : (2503710071609286086054795840016025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (20029680572874288688438366720128200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (21131397433380321184176248261176194419641 : Int) * 1 * (20029680572874288688438366720128200000000 : Int) = (21131397433380321184176248261176194419641 : Int) * 2503710071609286086054795840016025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK) = N3.frac (21131397433380321184176248261176194419641) (20029680572874288688438366720128200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (20029680572874288688438366720128200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1159989401959 : Int)-1) * 20029680572874288688438366720128200000000 < (21131397433380321184176248261176194419641 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19368490483057418698726431589507935548415 rfl
  have hInt18 : (21131397433380321184176248261176194419641 : Int) * 1099511627776 ≤ (1159989401959 : Int) * 20029680572874288688438366720128200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 661190089816869989711935130620264451584 rfl
  have hBridge19 : (rup (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK)) = N3.frac (1159989401959) 1099511627776 := root129_rup_cert (1159989401959 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G035082F00LogUp = N3.frac (1159989401959) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1159989401959 : Int) * 1099511627776 = (1159989401959 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G035082F00LogArgument / pow2z q11EdgeS000G035082F00LogK)) = q11EdgeS000G035082F00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G035082F00LogY_exact : logCoordinate q11EdgeS000G035082F00LogDown = q11EdgeS000G035082F00LogY := by
  have hBridge1 : q11EdgeS000G035082F00LogDown = N3.frac (579994700979) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((579994700979 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (30238887091 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS000G035082F00LogDown - (1 : Rat)) = N3.frac (30238887091) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((579994700979 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1129750514867 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS000G035082F00LogDown + (1 : Rat)) = N3.frac (1129750514867) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (30238887091 : Int) * 549755813888 * (1129750514867 : Int) = (30238887091 : Int) * 549755813888 * (1129750514867 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G035082F00LogDown - (1 : Rat)) / (q11EdgeS000G035082F00LogDown + (1 : Rat))) = N3.frac (30238887091) (1129750514867) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G035082F00LogDown = ((q11EdgeS000G035082F00LogDown - (1 : Rat)) / (q11EdgeS000G035082F00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G035082F00LogDown = N3.frac (30238887091) (1129750514867) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt23 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (30238887091 : Int) * 1129750514867 = (30238887091 : Int) * 1129750514867 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G035082F00LogDown = q11EdgeS000G035082F00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G035082F00LogH0 : Rat := ((1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836 : Rat) / 1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255)
def q11EdgeS000G035082F00LogH1 : Rat := ((438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301 : Rat) / 1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295)
def q11EdgeS000G035082F00LogH2 : Rat := ((205945728839661870057947121739315143824892948019010179292236270054259613856 : Rat) / 1029201680096297992245894855954158015250728941213793538391320852065909465655)
def q11EdgeS000G035082F00LogH3 : Rat := ((161364299001257995848080830148242888762375060350815 : Rat) / 1128920673848289433952438564507227269041634261739653)
def q11EdgeS000G035082F00LogH4 : Rat := ((14047927996897287686285108 : Rat) / 126357286358382907214741211)
def q11EdgeS000G035082F00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F00LogP1 : Rat := ((914390292502246442281 : Rat) / 1276336225842251588027689)
def q11EdgeS000G035082F00LogP2 : Rat := ((836109607022343806278820960887921864482961 : Rat) / 1629034161397243050436419285003213952441030680721)
def q11EdgeS000G035082F00LogP3 : Rat := ((764530508129099279031619722619581150063087745034691375794474041 : Rat) / 2079195313325854529789686577685167707577230184270289976548122933466483769)
def q11EdgeS000G035082F00LogP4 : Rat := ((699079274955058191173837497741750921314479315809449195887795416752017758951859327521 : Rat) / 2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841)
def q11EdgeS000G035082F00LogP5 : Rat := ((639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401 : Rat) / 3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449)
def q11EdgeS000G035082F00LogP6 : Rat := ((584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681 : Rat) / 4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361)
theorem q11EdgeS000G035082F00LogH6_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 6 0 = q11EdgeS000G035082F00LogH6 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G035082F00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G035082F00LogH5_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 5 1 = q11EdgeS000G035082F00LogH5 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914390292502246442281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1276336225842251588027689 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH6)) = q11EdgeS000G035082F00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 5 0 q11EdgeS000G035082F00LogH6 q11EdgeS000G035082F00LogH5 q11EdgeS000G035082F00LogH6_exact hBridge32
theorem q11EdgeS000G035082F00LogH4_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 4 2 = q11EdgeS000G035082F00LogH4 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH4 = N3.frac (14047927996897287686285108) (126357286358382907214741211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14039698484264767468304579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914390292502246442281 : Int) * (1 : Int) * (14039698484264767468304579 : Int) = (914390292502246442281 : Int) * 1276336225842251588027689 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH5) = N3.frac (914390292502246442281) (14039698484264767468304579) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14039698484264767468304579 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (126357286358382907214741211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14039698484264767468304579 + (914390292502246442281 : Int) * 9) * (126357286358382907214741211 : Int) = (14047927996897287686285108 : Int) * 9 * 14039698484264767468304579 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH5)) = N3.frac (14047927996897287686285108) (126357286358382907214741211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (126357286358382907214741211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (126357286358382907214741211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14047927996897287686285108 : Int) * 126357286358382907214741211 = (14047927996897287686285108 : Int) * 126357286358382907214741211 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH5)) = q11EdgeS000G035082F00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 4 1 q11EdgeS000G035082F00LogH5 q11EdgeS000G035082F00LogH4 q11EdgeS000G035082F00LogH5_exact hBridge32
theorem q11EdgeS000G035082F00LogH3_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 3 3 = q11EdgeS000G035082F00LogH3 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH3 = N3.frac (161364299001257995848080830148242888762375060350815) (1128920673848289433952438564507227269041634261739653) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F00LogH4 = N3.frac (14047927996897287686285108) (126357286358382907214741211) := rfl
  have hInt19 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (126357286358382907214741211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (161274381978327061993205509215318181291662037391379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914390292502246442281 : Int) * (14047927996897287686285108 : Int) * (161274381978327061993205509215318181291662037391379 : Int) = (12845288990133407839331561846386781530431851348 : Int) * 1276336225842251588027689 * 126357286358382907214741211 := rfl
  have hBridge23 : ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH4) = N3.frac (12845288990133407839331561846386781530431851348) (161274381978327061993205509215318181291662037391379) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (161274381978327061993205509215318181291662037391379 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1128920673848289433952438564507227269041634261739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 161274381978327061993205509215318181291662037391379 + (12845288990133407839331561846386781530431851348 : Int) * 7) * (1128920673848289433952438564507227269041634261739653 : Int) = (161364299001257995848080830148242888762375060350815 : Int) * 7 * 161274381978327061993205509215318181291662037391379 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH4)) = N3.frac (161364299001257995848080830148242888762375060350815) (1128920673848289433952438564507227269041634261739653) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1128920673848289433952438564507227269041634261739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1128920673848289433952438564507227269041634261739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (161364299001257995848080830148242888762375060350815 : Int) * 1128920673848289433952438564507227269041634261739653 = (161364299001257995848080830148242888762375060350815 : Int) * 1128920673848289433952438564507227269041634261739653 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH4)) = q11EdgeS000G035082F00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 3 2 q11EdgeS000G035082F00LogH4 q11EdgeS000G035082F00LogH3 q11EdgeS000G035082F00LogH4_exact hBridge32
theorem q11EdgeS000G035082F00LogH2_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 2 4 = q11EdgeS000G035082F00LogH2 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH2 = N3.frac (205945728839661870057947121739315143824892948019010179292236270054259613856) (1029201680096297992245894855954158015250728941213793538391320852065909465655) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F00LogH3 = N3.frac (161364299001257995848080830148242888762375060350815) (1128920673848289433952438564507227269041634261739653) := rfl
  have hInt19 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1128920673848289433952438564507227269041634261739653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (205840336019259598449178971190831603050145788242758707678264170413181893131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914390292502246442281 : Int) * (161364299001257995848080830148242888762375060350815 : Int) * (205840336019259598449178971190831603050145788242758707678264170413181893131 : Int) = (21078564080454321753630109696708154949431955250294322794419928215544145 : Int) * 1276336225842251588027689 * 1128920673848289433952438564507227269041634261739653 := rfl
  have hBridge23 : ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH3) = N3.frac (21078564080454321753630109696708154949431955250294322794419928215544145) (205840336019259598449178971190831603050145788242758707678264170413181893131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (205840336019259598449178971190831603050145788242758707678264170413181893131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1029201680096297992245894855954158015250728941213793538391320852065909465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 205840336019259598449178971190831603050145788242758707678264170413181893131 + (21078564080454321753630109696708154949431955250294322794419928215544145 : Int) * 5) * (1029201680096297992245894855954158015250728941213793538391320852065909465655 : Int) = (205945728839661870057947121739315143824892948019010179292236270054259613856 : Int) * 5 * 205840336019259598449178971190831603050145788242758707678264170413181893131 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH3)) = N3.frac (205945728839661870057947121739315143824892948019010179292236270054259613856) (1029201680096297992245894855954158015250728941213793538391320852065909465655) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1029201680096297992245894855954158015250728941213793538391320852065909465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1029201680096297992245894855954158015250728941213793538391320852065909465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (205945728839661870057947121739315143824892948019010179292236270054259613856 : Int) * 1029201680096297992245894855954158015250728941213793538391320852065909465655 = (205945728839661870057947121739315143824892948019010179292236270054259613856 : Int) * 1029201680096297992245894855954158015250728941213793538391320852065909465655 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH3)) = q11EdgeS000G035082F00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 2 3 q11EdgeS000G035082F00LogH3 q11EdgeS000G035082F00LogH2 q11EdgeS000G035082F00LogH3_exact hBridge32
theorem q11EdgeS000G035082F00LogH1_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 1 5 = q11EdgeS000G035082F00LogH1 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH1 = N3.frac (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301) (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F00LogH2 = N3.frac (205945728839661870057947121739315143824892948019010179292236270054259613856) (1029201680096297992245894855954158015250728941213793538391320852065909465655) := rfl
  have hInt19 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1029201680096297992245894855954158015250728941213793538391320852065909465655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914390292502246442281 : Int) * (205945728839661870057947121739315143824892948019010179292236270054259613856 : Int) * (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) = (188314775233286748156240038091387183446060883319361848982234005612554909396816515840716851845536 : Int) * 1276336225842251588027689 * 1029201680096297992245894855954158015250728941213793538391320852065909465655 := rfl
  have hBridge23 : ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH2) = N3.frac (188314775233286748156240038091387183446060883319361848982234005612554909396816515840716851845536) (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 + (188314775233286748156240038091387183446060883319361848982234005612554909396816515840716851845536 : Int) * 3) * (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) = (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301 : Int) * 3 * 1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH2)) = N3.frac (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301) (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301 : Int) * 1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 = (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301 : Int) * 1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH2)) = q11EdgeS000G035082F00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 1 4 q11EdgeS000G035082F00LogH2 q11EdgeS000G035082F00LogH1 q11EdgeS000G035082F00LogH2_exact hBridge32
theorem q11EdgeS000G035082F00LogH0_exact : hsum (q11EdgeS000G035082F00LogY ^ 2) 0 6 = q11EdgeS000G035082F00LogH0 := by
  have hBridge1 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt2 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge6 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge8 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G035082F00LogH0 = N3.frac (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836) (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G035082F00LogH1 = N3.frac (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301) (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295) := rfl
  have hInt19 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (914390292502246442281 : Int) * (438057444110104408534848658173408666601554471397129199481957139991307228556200971035843442630019301 : Int) * (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) = (400555474452624843089675493953072847663487235514049416919468753884850815992775267124938493936738492998056215697612465581 : Int) * 1276336225842251588027689 * 1313607388004613365360077254405951838254325231541429512898924717957084020940412463560008177334521295 := rfl
  have hBridge23 : ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH1) = N3.frac (400555474452624843089675493953072847663487235514049416919468753884850815992775267124938493936738492998056215697612465581) (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 + (400555474452624843089675493953072847663487235514049416919468753884850815992775267124938493936738492998056215697612465581 : Int) * 1) * (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) = (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836 : Int) * 1 * 1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH1)) = N3.frac (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836) (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836 : Int) * 1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 = (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836 : Int) * 1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G035082F00LogY ^ 2) * q11EdgeS000G035082F00LogH1)) = q11EdgeS000G035082F00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 0 5 q11EdgeS000G035082F00LogH1 q11EdgeS000G035082F00LogH0 q11EdgeS000G035082F00LogH1_exact hBridge32
theorem q11EdgeS000G035082F00LogP0_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F00LogP0 := by
  have hBridge1 : q11EdgeS000G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G035082F00LogP1_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F00LogP1 := by
  have hBridge1 : q11EdgeS000G035082F00LogP1 = N3.frac (914390292502246442281) (1276336225842251588027689) := rfl
  have hBridge2 : q11EdgeS000G035082F00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt4 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge8 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge10 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (914390292502246442281 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1 * 1276336225842251588027689 := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogP0 * (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (914390292502246442281 : Int) * 1276336225842251588027689 = (914390292502246442281 : Int) * 1276336225842251588027689 := rfl
  have hBridge19 : (q11EdgeS000G035082F00LogP0 * (q11EdgeS000G035082F00LogY ^ 2)) = q11EdgeS000G035082F00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 0 q11EdgeS000G035082F00LogP0 q11EdgeS000G035082F00LogP1 q11EdgeS000G035082F00LogP0_exact hBridge19
theorem q11EdgeS000G035082F00LogP2_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F00LogP2 := by
  have hBridge1 : q11EdgeS000G035082F00LogP2 = N3.frac (836109607022343806278820960887921864482961) (1629034161397243050436419285003213952441030680721) := rfl
  have hBridge2 : q11EdgeS000G035082F00LogP1 = N3.frac (914390292502246442281) (1276336225842251588027689) := rfl
  have hBridge3 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt4 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge8 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge10 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge9.trans hBridge8
  have hInt11 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1629034161397243050436419285003213952441030680721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (914390292502246442281 : Int) * (914390292502246442281 : Int) * (1629034161397243050436419285003213952441030680721 : Int) = (836109607022343806278820960887921864482961 : Int) * 1276336225842251588027689 * 1276336225842251588027689 := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogP1 * (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (836109607022343806278820960887921864482961) (1629034161397243050436419285003213952441030680721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1629034161397243050436419285003213952441030680721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1629034161397243050436419285003213952441030680721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (836109607022343806278820960887921864482961 : Int) * 1629034161397243050436419285003213952441030680721 = (836109607022343806278820960887921864482961 : Int) * 1629034161397243050436419285003213952441030680721 := rfl
  have hBridge19 : (q11EdgeS000G035082F00LogP1 * (q11EdgeS000G035082F00LogY ^ 2)) = q11EdgeS000G035082F00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 1 q11EdgeS000G035082F00LogP1 q11EdgeS000G035082F00LogP2 q11EdgeS000G035082F00LogP1_exact hBridge19
theorem q11EdgeS000G035082F00LogP3_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F00LogP3 := by
  have hBridge1 : q11EdgeS000G035082F00LogP3 = N3.frac (764530508129099279031619722619581150063087745034691375794474041) (2079195313325854529789686577685167707577230184270289976548122933466483769) := rfl
  have hBridge2 : q11EdgeS000G035082F00LogP2 = N3.frac (836109607022343806278820960887921864482961) (1629034161397243050436419285003213952441030680721) := rfl
  have hBridge3 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt4 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge8 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge10 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge9.trans hBridge8
  have hInt11 : (1629034161397243050436419285003213952441030680721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2079195313325854529789686577685167707577230184270289976548122933466483769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (836109607022343806278820960887921864482961 : Int) * (914390292502246442281 : Int) * (2079195313325854529789686577685167707577230184270289976548122933466483769 : Int) = (764530508129099279031619722619581150063087745034691375794474041 : Int) * 1629034161397243050436419285003213952441030680721 * 1276336225842251588027689 := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogP2 * (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (764530508129099279031619722619581150063087745034691375794474041) (2079195313325854529789686577685167707577230184270289976548122933466483769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2079195313325854529789686577685167707577230184270289976548122933466483769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2079195313325854529789686577685167707577230184270289976548122933466483769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (764530508129099279031619722619581150063087745034691375794474041 : Int) * 2079195313325854529789686577685167707577230184270289976548122933466483769 = (764530508129099279031619722619581150063087745034691375794474041 : Int) * 2079195313325854529789686577685167707577230184270289976548122933466483769 := rfl
  have hBridge19 : (q11EdgeS000G035082F00LogP2 * (q11EdgeS000G035082F00LogY ^ 2)) = q11EdgeS000G035082F00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 2 q11EdgeS000G035082F00LogP2 q11EdgeS000G035082F00LogP3 q11EdgeS000G035082F00LogP2_exact hBridge19
theorem q11EdgeS000G035082F00LogP4_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F00LogP4 := by
  have hBridge1 : q11EdgeS000G035082F00LogP4 = N3.frac (699079274955058191173837497741750921314479315809449195887795416752017758951859327521) (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841) := rfl
  have hBridge2 : q11EdgeS000G035082F00LogP3 = N3.frac (764530508129099279031619722619581150063087745034691375794474041) (2079195313325854529789686577685167707577230184270289976548122933466483769) := rfl
  have hBridge3 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt4 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge8 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge10 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge9.trans hBridge8
  have hInt11 : (2079195313325854529789686577685167707577230184270289976548122933466483769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (764530508129099279031619722619581150063087745034691375794474041 : Int) * (914390292502246442281 : Int) * (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 : Int) = (699079274955058191173837497741750921314479315809449195887795416752017758951859327521 : Int) * 2079195313325854529789686577685167707577230184270289976548122933466483769 * 1276336225842251588027689 := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogP3 * (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (699079274955058191173837497741750921314479315809449195887795416752017758951859327521) (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (699079274955058191173837497741750921314479315809449195887795416752017758951859327521 : Int) * 2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 = (699079274955058191173837497741750921314479315809449195887795416752017758951859327521 : Int) * 2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 := rfl
  have hBridge19 : (q11EdgeS000G035082F00LogP3 * (q11EdgeS000G035082F00LogY ^ 2)) = q11EdgeS000G035082F00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 3 q11EdgeS000G035082F00LogP3 q11EdgeS000G035082F00LogP4 q11EdgeS000G035082F00LogP3_exact hBridge19
theorem q11EdgeS000G035082F00LogP5_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F00LogP5 := by
  have hBridge1 : q11EdgeS000G035082F00LogP5 = N3.frac (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401) (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449) := rfl
  have hBridge2 : q11EdgeS000G035082F00LogP4 = N3.frac (699079274955058191173837497741750921314479315809449195887795416752017758951859327521) (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841) := rfl
  have hBridge3 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt4 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge8 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge10 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge9.trans hBridge8
  have hInt11 : (2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (699079274955058191173837497741750921314479315809449195887795416752017758951859327521 : Int) * (914390292502246442281 : Int) * (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 : Int) = (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401 : Int) * 2653752298999218919919347988698892602533990366750362652321060036276937416041237300121228641079841 * 1276336225842251588027689 := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogP4 * (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401) (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401 : Int) * 3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 = (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401 : Int) * 3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 := rfl
  have hBridge19 : (q11EdgeS000G035082F00LogP4 * (q11EdgeS000G035082F00LogY ^ 2)) = q11EdgeS000G035082F00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 4 q11EdgeS000G035082F00LogP4 q11EdgeS000G035082F00LogP5 q11EdgeS000G035082F00LogP4_exact hBridge19
theorem q11EdgeS000G035082F00LogP6_exact : (q11EdgeS000G035082F00LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F00LogP6 := by
  have hBridge1 : q11EdgeS000G035082F00LogP6 = N3.frac (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681) (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361) := rfl
  have hBridge2 : q11EdgeS000G035082F00LogP5 = N3.frac (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401) (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449) := rfl
  have hBridge3 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hInt4 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge8 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge10 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge9.trans hBridge8
  have hInt11 : (3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (639231302708414025022996055003016003978841537356813674924265346717000713529254892296552812929407401315401 : Int) * (914390292502246442281 : Int) * (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 : Int) = (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681 : Int) * 3387080193624861442262660609825992294078553873669313232688208257458324849029033237747741915742427420603859816880367717449 * 1276336225842251588027689 := rfl
  have hBridge15 : (q11EdgeS000G035082F00LogP5 * (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681) (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681 : Int) * 4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 = (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681 : Int) * 4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 := rfl
  have hBridge19 : (q11EdgeS000G035082F00LogP5 * (q11EdgeS000G035082F00LogY ^ 2)) = q11EdgeS000G035082F00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00LogY ^ 2) 5 q11EdgeS000G035082F00LogP5 q11EdgeS000G035082F00LogP6 q11EdgeS000G035082F00LogP5_exact hBridge19
def q11EdgeS000G035082F00LogPositive : QI := ⟨((2345243243183 : Rat) / 1099511627776), ((2345243243185 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082F00LogPositive_exact : logPos q11EdgeS000G035082F00LogArgument q11EdgeS000G035082F00LogK = q11EdgeS000G035082F00LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G035082F00LogArgument q11EdgeS000G035082F00LogK q11EdgeS000G035082F00LogDown q11EdgeS000G035082F00LogUp q11EdgeS000G035082F00LogY q11EdgeS000G035082F00LogH0 q11EdgeS000G035082F00LogP6 q11EdgeS000G035082F00LogPositive
    q11EdgeS000G035082F00LogDown_exact q11EdgeS000G035082F00LogUp_exact q11EdgeS000G035082F00LogY_exact q11EdgeS000G035082F00LogH0_exact q11EdgeS000G035082F00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00LogDown = N3.frac (579994700979) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082F00LogUp = N3.frac (1159989401959) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082F00LogY = N3.frac (30238887091) (1129750514867) := rfl
  have hBridge7 : q11EdgeS000G035082F00LogH0 = N3.frac (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836) (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255) := rfl
  have hBridge8 : q11EdgeS000G035082F00LogP6 = N3.frac (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681) (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (579994700979 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 579994700978 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G035082F00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1129750514867 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1129750514866 rfl
  have hInt15 : (0 : Int) * 1129750514867 ≤ (30238887091 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30238887091 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G035082F00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (30238887091 : Int) * (1677005251318759038763106677357819258416547654701824099597582556195755651085364227952257186786438311691908665571479632602836 : Int) * (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) = (50710772445642033423393275113011262761243335976549314219474037453354617626595520491658691209828405237288291316500451600083320250390076 : Int) * 1129750514867 * 1676604695844306413920017001863866185568884167466310050180663087441870800269371452685132248292501573198910609355782020137255 := rfl
  have hBridge21 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0) = N3.frac (50710772445642033423393275113011262761243335976549314219474037453354617626595520491658691209828405237288291316500451600083320250390076) (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (50710772445642033423393275113011262761243335976549314219474037453354617626595520491658691209828405237288291316500451600083320250390076 : Int) * (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) = (101421544891284066846786550226022525522486671953098628438948074906709235253191040983317382419656810474576582633000903200166640500780152 : Int) * 1 * 1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) = N3.frac (101421544891284066846786550226022525522486671953098628438948074906709235253191040983317382419656810474576582633000903200166640500780152) (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (4883971523090171805849465578544781933556296579954587955499234024708673500418475450905882217294922227860495163876132217224859900132781407787075271840631681987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (30238887091 : Int) * (584506897860138738777622573040818942595649053888704266940916292954961056314452283218480210276699692969968509399381751822869681 : Int) * (4883971523090171805849465578544781933556296579954587955499234024708673500418475450905882217294922227860495163876132217224859900132781407787075271840631681987 : Int) = (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * 1129750514867 * 4323053150956198391223251590708479911709112527567115047224085864647272960452301944421807478355539959618236578989616731646702480539956060740445361 := rfl
  have hBridge31 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) = N3.frac (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971) (4883971523090171805849465578544781933556296579954587955499234024708673500418475450905882217294922227860495163876132217224859900132781407787075271840631681987) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1129750514867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (30238887091 : Int) * (30238887091 : Int) * (1276336225842251588027689 : Int) = (914390292502246442281 : Int) * 1129750514867 * 1129750514867 := rfl
  have hBridge36 : (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) = N3.frac (914390292502246442281) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G035082F00LogY ^ 2) = (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogY) := pow_two q11EdgeS000G035082F00LogY
  have hBridge38 : (q11EdgeS000G035082F00LogY ^ 2) = N3.frac (914390292502246442281) (1276336225842251588027689) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1276336225842251588027689 - (914390292502246442281 : Int) * 1) * (1276336225842251588027689 : Int) = (1275421835549749341585408 : Int) * 1 * 1276336225842251588027689 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2)) = N3.frac (1275421835549749341585408) (1276336225842251588027689) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (4883971523090171805849465578544781933556296579954587955499234024708673500418475450905882217294922227860495163876132217224859900132781407787075271840631681987 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1276336225842251588027689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4880472557802538404085293584191578243651930545324103990865129242708673131455772841775912198746384589238534382253622250594947055241619069583539505257422782464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1275421835549749341585408 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * 1276336225842251588027689 * (4880472557802538404085293584191578243651930545324103990865129242708673131455772841775912198746384589238534382253622250594947055241619069583539505257422782464 : Int) = (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * 4883971523090171805849465578544781933556296579954587955499234024708673500418475450905882217294922227860495163876132217224859900132781407787075271840631681987 * (1275421835549749341585408 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))) = N3.frac (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971) (4880472557802538404085293584191578243651930545324103990865129242708673131455772841775912198746384589238534382253622250594947055241619069583539505257422782464) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4880472557802538404085293584191578243651930545324103990865129242708673131455772841775912198746384589238534382253622250594947055241619069583539505257422782464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * (2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 : Int) = (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * 1 * 4880472557802538404085293584191578243651930545324103990865129242708673131455772841775912198746384589238534382253622250594947055241619069583539505257422782464 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2)))) = N3.frac (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971) (2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS000G035082F00LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS000G035082F00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS000G035082F00LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G035082F00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1159989401959 : Int) * 549755813888 - (579994700979 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS000G035082F00LogUp - q11EdgeS000G035082F00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1159989401958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (579994700979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1159989401958 : Int) = (1 : Int) * 1099511627776 * (579994700979 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G035082F00LogUp - q11EdgeS000G035082F00LogDown) / q11EdgeS000G035082F00LogDown) = N3.frac (1) (1159989401958) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((101421544891284066846786550226022525522486671953098628438948074906709235253191040983317382419656810474576582633000903200166640500780152 : Int) * 2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 - (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * 1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085) * (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) = (21559208824922137925508565363285103404851739089527321255703794487991697274701371909550928420494224358805265948392443649007369439758098765519684485324668855121 : Int) * 1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 * 2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) = N3.frac (21559208824922137925508565363285103404851739089527321255703794487991697274701371909550928420494224358805265948392443649007369439758098765519684485324668855121) (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G035082F00LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((21559208824922137925508565363285103404851739089527321255703794487991697274701371909550928420494224358805265948392443649007369439758098765519684485324668855121 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280) * (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 : Int) = (81903785958487811511379298161387683021869002987567775541381028511952289348936109169494622182594158769477187652342981018138180562086197204187720928241284565478060059212724353 : Int) * 402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogK : Rat) * L2.lo)) = N3.frac (81903785958487811511379298161387683021869002987567775541381028511952289348936109169494622182594158769477187652342981018138180562086197204187720928241284565478060059212724353) (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((101421544891284066846786550226022525522486671953098628438948074906709235253191040983317382419656810474576582633000903200166640500780152 : Int) * 2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 + (17674838088303404831491672343594224539323842208401502808316291750747346130194815183750777163175059883833244209553477018577539715366187971 : Int) * 1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085) * (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) = (21559208824922137931341261932425226999243990962913415353680662416764193201445748187297552643458513369443022412240213410672340028910746181650272591395510885551 : Int) * 1894145018358535106396649623613096521789638253489748430068260729404915378538015720961499887144438933936876749123203444433485198258070085 * 2440236278901269202042646792095789121825965272662051995432564621354336565727886420887956099373192294619267191126811125297473527620809534791769752628711391232 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) = N3.frac (21559208824922137931341261932425226999243990962913415353680662416764193201445748187297552643458513369443022412240213410672340028910746181650272591395510885551) (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1159989401958 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((21559208824922137931341261932425226999243990962913415353680662416764193201445748187297552643458513369443022412240213410672340028910746181650272591395510885551 : Int) * 1159989401958 + (1 : Int) * 402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280) * (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) = (21559208825269243676737794322161397262172586543430870188471447584909708844342610783242864123533756193566459470353407657749330128904191394399861377876617665711 : Int) * 402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 * 1159989401958 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogUp - q11EdgeS000G035082F00LogDown) / q11EdgeS000G035082F00LogDown)) = N3.frac (21559208825269243676737794322161397262172586543430870188471447584909708844342610783242864123533756193566459470353407657749330128904191394399861377876617665711) (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G035082F00LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((21559208825269243676737794322161397262172586543430870188471447584909708844342610783242864123533756193566459470353407657749330128904191394399861377876617665711 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280) * (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 : Int) = (81903785958520914095496915379112714122364528120318378697286895698201614844406190342558122806590400874303230952127707561047659507699473126572214402126272351800837428478396287 : Int) * 402638986018709418337036720695805205101284269989238579246373162523465533345101259446512756396576728612179086535923835674083132057433573240642009183737379553280 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogUp - q11EdgeS000G035082F00LogDown) / q11EdgeS000G035082F00LogDown)) + ((q11EdgeS000G035082F00LogK : Rat) * L2.hi)) = N3.frac (81903785958520914095496915379112714122364528120318378697286895698201614844406190342558122806590400874303230952127707561047659507699473126572214402126272351800837428478396287) (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (2345243243183 : Int) * 38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 ≤ (81903785958487811511379298161387683021869002987567775541381028511952289348936109169494622182594158769477187652342981018138180562086197204187720928241284565478060059212724353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13014895959448393049931865076169477535659027283825535509385540378776153843944702408847348172266399687737184284412382615605363359001582438505746183458447319673498418626428928 rfl
  have hInt114 : (81903785958487811511379298161387683021869002987567775541381028511952289348936109169494622182594158769477187652342981018138180562086197204187720928241284565478060059212724353 : Int) * 1099511627776 < ((2345243243183 : Int)+1) * 38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25383750015541442530611340251418146547028757863768780901286949028140038529817548438636549646926174680947497277622590116374305454459108368898009880359280680326501581373571071 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogK : Rat) * L2.lo))) = N3.frac (2345243243183) 1099511627776 := root129_rdn_cert (2345243243183 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((2345243243185 : Int)-1) * 38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 < (81903785958520914095496915379112714122364528120318378697286895698201614844406190342558122806590400874303230952127707561047659507699473126572214402126272351800837428478396287 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11012926131211829168721804634641332367505406332093956880573890678226626372083587264263333137345119182815534299811716394878878562343146443633857669276533946227480369364467711 rfl
  have hInt118 : (81903785958520914095496915379112714122364528120318378697286895698201614844406190342558122806590400874303230952127707561047659507699473126572214402126272351800837428478396287 : Int) * 1099511627776 ≤ (2345243243185 : Int) * 38398645974989835580543205327587624082687785147594316410672489406916192373762250847483897819192574368684681562034972731979668813460690807403756063817728000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27385719843778006411821400692946291715182378815500359530098598728689566001678663583220564681847455185869147262223256337100790251117544363769898394541194053772519630635532288 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogUp - q11EdgeS000G035082F00LogDown) / q11EdgeS000G035082F00LogDown)) + ((q11EdgeS000G035082F00LogK : Rat) * L2.hi))) = N3.frac (2345243243185) 1099511627776 := root129_rup_cert (2345243243185 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G035082F00LogPositive.lo = N3.frac (2345243243183) (1099511627776) := rfl
  have hBridge121 : q11EdgeS000G035082F00LogPositive.hi = N3.frac (2345243243185) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (2345243243183 : Int) * 1099511627776 = (2345243243183 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) - ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogK : Rat) * L2.lo))) = q11EdgeS000G035082F00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (2345243243185 : Int) * 1099511627776 = (2345243243185 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogH0)) + ((2 : Rat) * ((q11EdgeS000G035082F00LogY * q11EdgeS000G035082F00LogP6) / ((1 : Rat) - (q11EdgeS000G035082F00LogY ^ 2))))) + ((q11EdgeS000G035082F00LogUp - q11EdgeS000G035082F00LogDown) / q11EdgeS000G035082F00LogDown)) + ((q11EdgeS000G035082F00LogK : Rat) * L2.hi))) = q11EdgeS000G035082F00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G035082F00LogValue : QI := ⟨((2345243243183 : Rat) / 1099511627776), ((2345243243185 : Rat) / 1099511627776)⟩
theorem q11EdgeS000G035082F00LogValue_exact : logI q11EdgeS000G035082F00LogArgument = q11EdgeS000G035082F00LogValue := by
  refine q11LogI082_exact q11EdgeS000G035082F00LogArgument q11EdgeS000G035082F00LogK q11EdgeS000G035082F00LogPositive q11EdgeS000G035082F00LogValue q11EdgeS000G035082F00LogK_exact q11EdgeS000G035082F00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00LogArgument = N3.frac (21131397433380321184176248261176194419641) (2503710071609286086054795840016025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (2503710071609286086054795840016025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2503710071609286086054795840016024999999 rfl
  have hInt7 : (0 : Int) * 2503710071609286086054795840016025000000 < (21131397433380321184176248261176194419641 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21131397433380321184176248261176194419640 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G035082F00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F00LogPositive.lo = N3.frac (2345243243183) (1099511627776) := rfl
  have hBridge10 : q11EdgeS000G035082F00LogPositive.hi = N3.frac (2345243243185) (1099511627776) := rfl
  have hBridge11 : q11EdgeS000G035082F00LogValue.lo = N3.frac (2345243243183) (1099511627776) := rfl
  have hBridge12 : q11EdgeS000G035082F00LogValue.hi = N3.frac (2345243243185) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2345243243183 : Int) * 1099511627776 = (2345243243183 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS000G035082F00LogPositive.lo = q11EdgeS000G035082F00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2345243243185 : Int) * 1099511627776 = (2345243243185 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS000G035082F00LogPositive.hi = q11EdgeS000G035082F00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G035082F00AtanMagnitude : Rat := ((145332973019190628629 : Rat) / 3118394905000000000)
def q11EdgeS000G035082F00AtanReduced : Rat := ((3118394905000000000 : Rat) / 145332973019190628629)
def q11EdgeS000G035082F00AtanRatio : Rat := ((3118394905000000000 : Rat) / 145332973019190628629)
def q11EdgeS000G035082F00AtanDown : Rat := ((11796054903 : Rat) / 549755813888)
def q11EdgeS000G035082F00AtanUp : Rat := ((23592109807 : Rat) / 1099511627776)
def q11EdgeS000G035082F00AtanIndex : Nat := 0
theorem q11EdgeS000G035082F00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G035082F00AtanArgument = q11EdgeS000G035082F00AtanMagnitude := by
  have hBridge1 : q11EdgeS000G035082F00AtanArgument = N3.frac (145332973019190628629) (3118394905000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (0 : Int) * 3118394905000000000 ≤ (145332973019190628629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145332973019190628629 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G035082F00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G035082F00AtanMagnitude = N3.frac (145332973019190628629) (3118394905000000000) := rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145332973019190628629 : Int) * 3118394905000000000 = (145332973019190628629 : Int) * 3118394905000000000 := rfl
  have hBridge11 : q11EdgeS000G035082F00AtanArgument = q11EdgeS000G035082F00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G035082F00AtanReduced_exact : q11AtanPArg082 q11EdgeS000G035082F00AtanMagnitude = q11EdgeS000G035082F00AtanReduced := by
  have hBridge1 : q11EdgeS000G035082F00AtanMagnitude = N3.frac (145332973019190628629) (3118394905000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt5 : (1 : Int) * 3118394905000000000 < (145332973019190628629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142214578114190628628 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (3118394905000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 3118394905000000000 * (145332973019190628629 : Int) = (3118394905000000000 : Int) * 1 * (145332973019190628629 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G035082F00AtanMagnitude) = N3.frac (3118394905000000000) (145332973019190628629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G035082F00AtanReduced = N3.frac (3118394905000000000) (145332973019190628629) := rfl
  have hInt14 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3118394905000000000 : Int) * 145332973019190628629 = (3118394905000000000 : Int) * 145332973019190628629 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G035082F00AtanMagnitude) = q11EdgeS000G035082F00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G035082F00AtanIndex_exact : atIdx q11EdgeS000G035082F00AtanReduced = q11EdgeS000G035082F00AtanIndex := by
  have hBridge1 : q11EdgeS000G035082F00AtanReduced = N3.frac (3118394905000000000) (145332973019190628629) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (145332973019190628629 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 145332973019190628628 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (3118394905000000000 : Int) * 8 < (1 : Int) * 145332973019190628629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 120385813779190628628 rfl
  have hBridge13 : q11EdgeS000G035082F00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G035082F00AtanIndex]
theorem q11EdgeS000G035082F00AtanRatio_exact : (q11EdgeS000G035082F00AtanReduced - (q11EdgeS000G035082F00AtanIndex : Rat) / 4) / (1 + q11EdgeS000G035082F00AtanReduced * ((q11EdgeS000G035082F00AtanIndex : Rat) / 4)) = q11EdgeS000G035082F00AtanRatio := by
  have hBridge1 : q11EdgeS000G035082F00AtanReduced = N3.frac (3118394905000000000) (145332973019190628629) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G035082F00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G035082F00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G035082F00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((3118394905000000000 : Int) * 1 - (0 : Int) * 145332973019190628629) * (145332973019190628629 : Int) = (3118394905000000000 : Int) * 145332973019190628629 * 1 := rfl
  have hBridge16 : (q11EdgeS000G035082F00AtanReduced - ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (3118394905000000000) (145332973019190628629) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3118394905000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 145332973019190628629 * 1 := rfl
  have hBridge22 : (q11EdgeS000G035082F00AtanReduced * ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G035082F00AtanReduced * ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (3118394905000000000 : Int) * 1 * (145332973019190628629 : Int) = (3118394905000000000 : Int) * 145332973019190628629 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F00AtanReduced - ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F00AtanReduced * ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (3118394905000000000) (145332973019190628629) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G035082F00AtanRatio = N3.frac (3118394905000000000) (145332973019190628629) := rfl
  have hInt35 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (145332973019190628629 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (3118394905000000000 : Int) * 145332973019190628629 = (3118394905000000000 : Int) * 145332973019190628629 := rfl
  have hBridge38 : ((q11EdgeS000G035082F00AtanReduced - ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G035082F00AtanReduced * ((q11EdgeS000G035082F00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G035082F00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G035082F00AtanDown_exact : rdn q11EdgeS000G035082F00AtanRatio = q11EdgeS000G035082F00AtanDown := by
  have hBridge1 : q11EdgeS000G035082F00AtanRatio = N3.frac (3118394905000000000) (145332973019190628629) := rfl
  have hInt2 : 0 < (145332973019190628629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (23592109806 : Int) * 145332973019190628629 ≤ (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 143754225418464764026 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 < ((23592109806 : Int)+1) * 145332973019190628629 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1578747600725864602 rfl
  have hBridge5 : (rdn q11EdgeS000G035082F00AtanRatio) = N3.frac (23592109806) 1099511627776 := root129_rdn_cert (23592109806 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23592109806 : Int) * 549755813888 = (11796054903 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G035082F00AtanRatio) = q11EdgeS000G035082F00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G035082F00AtanUp_exact : rup q11EdgeS000G035082F00AtanRatio = q11EdgeS000G035082F00AtanUp := by
  have hBridge1 : q11EdgeS000G035082F00AtanRatio = N3.frac (3118394905000000000) (145332973019190628629) := rfl
  have hInt2 : 0 < (145332973019190628629 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((23592109807 : Int)-1) * 145332973019190628629 < (3118394905000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 143754225418464764025 rfl
  have hInt4 : (3118394905000000000 : Int) * 1099511627776 ≤ (23592109807 : Int) * 145332973019190628629 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1578747600725864603 rfl
  have hBridge5 : (rup q11EdgeS000G035082F00AtanRatio) = N3.frac (23592109807) 1099511627776 := root129_rup_cert (23592109807 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G035082F00AtanUp = N3.frac (23592109807) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (23592109807 : Int) * 1099511627776 = (23592109807 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G035082F00AtanRatio) = q11EdgeS000G035082F00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G035082F00AtanH0 : Rat := ((970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693 : Rat) / (385 * 2 ^ 390))
def q11EdgeS000G035082F00AtanH1 : Rat := ((3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449 : Rat) / (1155 * 2 ^ 312))
def q11EdgeS000G035082F00AtanH2 : Rat := ((2125039063222273943168880442536468286025875127548736796672381757469697293 : Rat) / (385 * 2 ^ 234))
def q11EdgeS000G035082F00AtanH3 : Rat := ((1004422710958606182013203539261748146518349193575 : Rat) / (77 * 2 ^ 156))
def q11EdgeS000G035082F00AtanH4 : Rat := ((3323293681738758917387303 : Rat) / (99 * 2 ^ 78))
def q11EdgeS000G035082F00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G035082F00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G035082F00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G035082F00AtanP1 : Rat := ((139146911274590339409 : Rat) / (1 * 2 ^ 78))
def q11EdgeS000G035082F00AtanP2 : Rat := ((19361862917258716113807685694749818469281 : Rat) / (1 * 2 ^ 156))
def q11EdgeS000G035082F00AtanP3 : Rat := ((2694143421458579445102865654037356044085346163812006630194929 : Rat) / (1 * 2 ^ 234))
def q11EdgeS000G035082F00AtanP4 : Rat := ((374881735626718200748993696673079535002302106370513477387538712068902901940656961 : Rat) / (1 * 2 ^ 312))
def q11EdgeS000G035082F00AtanP5 : Rat := ((52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049 : Rat) / (1 * 2 ^ 390))
def q11EdgeS000G035082F00AtanP6 : Rat := ((7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS000G035082F00AtanH6_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 6 0 = q11EdgeS000G035082F00AtanH6 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G035082F00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G035082F00AtanH5_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 5 1 = q11EdgeS000G035082F00AtanH5 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-139146911274590339409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH6)) = q11EdgeS000G035082F00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F00AtanDown ^ 2) 5 0 q11EdgeS000G035082F00AtanH6 q11EdgeS000G035082F00AtanH5 q11EdgeS000G035082F00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_542a450e1c6d8ec3 : q11EdgeS000G035082F00AtanH4 = N3.frac (3323293681738758917387303) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanH4_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 4 2 = q11EdgeS000G035082F00AtanH4 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH4 = N3.frac (3323293681738758917387303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_542a450e1c6d8ec3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-139146911274590339409 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-139146911274590339409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH5) = N3.frac (-139146911274590339409) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-139146911274590339409 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3323293681738758917387303 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH5)) = N3.frac (3323293681738758917387303) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3323293681738758917387303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3323293681738758917387303 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH5)) = q11EdgeS000G035082F00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F00AtanDown ^ 2) 4 1 q11EdgeS000G035082F00AtanH5 q11EdgeS000G035082F00AtanH4 q11EdgeS000G035082F00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_d39fcadbde8ecb87 : q11EdgeS000G035082F00AtanH3 = N3.frac (1004422710958606182013203539261748146518349193575) (((77 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanH3_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 3 3 = q11EdgeS000G035082F00AtanH3 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH3 = N3.frac (1004422710958606182013203539261748146518349193575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d39fcadbde8ecb87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F00AtanH4 = N3.frac (3323293681738758917387303) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_542a450e1c6d8ec3
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-139146911274590339409 : Int) * (3323293681738758917387303 : Int) * (((11 * 2 ^ 156 : Nat) : Int) : Int) = (-51380672341367750261397604385204213586347103 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH4) = N3.frac (-51380672341367750261397604385204213586347103) (((11 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 156 : Nat) : Int) + (-51380672341367750261397604385204213586347103 : Int) * 7) * (((77 * 2 ^ 156 : Nat) : Int) : Int) = (1004422710958606182013203539261748146518349193575 : Int) * 7 * ((11 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH4)) = N3.frac (1004422710958606182013203539261748146518349193575) (((77 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (1004422710958606182013203539261748146518349193575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) = (1004422710958606182013203539261748146518349193575 : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH4)) = q11EdgeS000G035082F00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F00AtanDown ^ 2) 3 2 q11EdgeS000G035082F00AtanH4 q11EdgeS000G035082F00AtanH3 q11EdgeS000G035082F00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a8fc2872b34da964 : q11EdgeS000G035082F00AtanH2 = N3.frac (2125039063222273943168880442536468286025875127548736796672381757469697293) (((385 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanH2_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 2 4 = q11EdgeS000G035082F00AtanH2 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH2 = N3.frac (2125039063222273943168880442536468286025875127548736796672381757469697293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8fc2872b34da964
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F00AtanH3 = N3.frac (1004422710958606182013203539261748146518349193575) (((77 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d39fcadbde8ecb87
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-139146911274590339409 : Int) * (1004422710958606182013203539261748146518349193575 : Int) * (((77 * 2 ^ 234 : Nat) : Int) : Int) = (-139762317843940672204872608971110665813287175948452463535140692097175 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((77 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH3) = N3.frac (-139762317843940672204872608971110665813287175948452463535140692097175) (((77 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 234 : Nat) : Int) + (-139762317843940672204872608971110665813287175948452463535140692097175 : Int) * 5) * (((385 * 2 ^ 234 : Nat) : Int) : Int) = (2125039063222273943168880442536468286025875127548736796672381757469697293 : Int) * 5 * ((77 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH3)) = N3.frac (2125039063222273943168880442536468286025875127548736796672381757469697293) (((385 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (2125039063222273943168880442536468286025875127548736796672381757469697293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) = (2125039063222273943168880442536468286025875127548736796672381757469697293 : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH3)) = q11EdgeS000G035082F00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F00AtanDown ^ 2) 2 3 q11EdgeS000G035082F00AtanH3 q11EdgeS000G035082F00AtanH2 q11EdgeS000G035082F00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_41e3330ac726f947 : q11EdgeS000G035082F00AtanH1 = N3.frac (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449) (((1155 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanH1_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 1 5 = q11EdgeS000G035082F00AtanH1 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH1 = N3.frac (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41e3330ac726f947
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F00AtanH2 = N3.frac (2125039063222273943168880442536468286025875127548736796672381757469697293) (((385 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8fc2872b34da964
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-139146911274590339409 : Int) * (2125039063222273943168880442536468286025875127548736796672381757469697293 : Int) * (((385 * 2 ^ 312 : Nat) : Int) : Int) = (-295692621985228323215326876170782224572595937590147270238855803752136282986036023717358519837 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((385 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH2) = N3.frac (-295692621985228323215326876170782224572595937590147270238855803752136282986036023717358519837) (((385 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 312 : Nat) : Int) + (-295692621985228323215326876170782224572595937590147270238855803752136282986036023717358519837 : Int) * 3) * (((1155 * 2 ^ 312 : Nat) : Int) : Int) = (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449 : Int) * 3 * ((385 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH2)) = N3.frac (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449) (((1155 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) = (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449 : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH2)) = q11EdgeS000G035082F00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F00AtanDown ^ 2) 1 4 q11EdgeS000G035082F00AtanH2 q11EdgeS000G035082F00AtanH1 q11EdgeS000G035082F00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_adf7064753528e9b : q11EdgeS000G035082F00AtanH0 = N3.frac (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693) (((385 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanH0_exact : hsum (-q11EdgeS000G035082F00AtanDown ^ 2) 0 6 = q11EdgeS000G035082F00AtanH0 := by
  have hBridge1 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge8 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (-139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G035082F00AtanH0 = N3.frac (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_adf7064753528e9b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G035082F00AtanH1 = N3.frac (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449) (((1155 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_41e3330ac726f947
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-139146911274590339409 : Int) * (3211437175374475493632242132165540638178005810262664387992451475602628725625833344111818250497449 : Int) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (-148953854568584385720294715055572968581481272216460975672551394629000721822129985405390087349425968927418034666222547 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1155 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH1) = N3.frac (-148953854568584385720294715055572968581481272216460975672551394629000721822129985405390087349425968927418034666222547) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 390 : Nat) : Int) + (-148953854568584385720294715055572968581481272216460975672551394629000721822129985405390087349425968927418034666222547 : Int) * 1) * (((385 * 2 ^ 390 : Nat) : Int) : Int) = (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693 : Int) * 1 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH1)) = N3.frac (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693) (((385 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) = (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693 : Int) * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G035082F00AtanDown ^ 2)) * q11EdgeS000G035082F00AtanH1)) = q11EdgeS000G035082F00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G035082F00AtanDown ^ 2) 0 5 q11EdgeS000G035082F00AtanH1 q11EdgeS000G035082F00AtanH0 q11EdgeS000G035082F00AtanH1_exact hBridge33
theorem q11EdgeS000G035082F00AtanP0_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G035082F00AtanP0 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G035082F00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_8eab6d6b057ad93e : q11EdgeS000G035082F00AtanP1 = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanP1_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G035082F00AtanP1 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP1 = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8eab6d6b057ad93e
  have hBridge2 : q11EdgeS000G035082F00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge10 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (139146911274590339409 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00AtanP0 * (q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (139146911274590339409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (139146911274590339409 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F00AtanP0 * (q11EdgeS000G035082F00AtanDown ^ 2)) = q11EdgeS000G035082F00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00AtanDown ^ 2) 0 q11EdgeS000G035082F00AtanP0 q11EdgeS000G035082F00AtanP1 q11EdgeS000G035082F00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_f4a428f9dbd2b169 : q11EdgeS000G035082F00AtanP2 = N3.frac (19361862917258716113807685694749818469281) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanP2_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G035082F00AtanP2 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP2 = N3.frac (19361862917258716113807685694749818469281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4a428f9dbd2b169
  have hBridge2 : q11EdgeS000G035082F00AtanP1 = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_8eab6d6b057ad93e
  have hBridge3 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge10 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (139146911274590339409 : Int) * (139146911274590339409 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (19361862917258716113807685694749818469281 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00AtanP1 * (q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (19361862917258716113807685694749818469281) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (19361862917258716113807685694749818469281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (19361862917258716113807685694749818469281 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F00AtanP1 * (q11EdgeS000G035082F00AtanDown ^ 2)) = q11EdgeS000G035082F00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00AtanDown ^ 2) 1 q11EdgeS000G035082F00AtanP1 q11EdgeS000G035082F00AtanP2 q11EdgeS000G035082F00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_50d5c542c30d9816 : q11EdgeS000G035082F00AtanP3 = N3.frac (2694143421458579445102865654037356044085346163812006630194929) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanP3_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G035082F00AtanP3 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP3 = N3.frac (2694143421458579445102865654037356044085346163812006630194929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50d5c542c30d9816
  have hBridge2 : q11EdgeS000G035082F00AtanP2 = N3.frac (19361862917258716113807685694749818469281) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_f4a428f9dbd2b169
  have hBridge3 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge10 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (19361862917258716113807685694749818469281 : Int) * (139146911274590339409 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (2694143421458579445102865654037356044085346163812006630194929 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00AtanP2 * (q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (2694143421458579445102865654037356044085346163812006630194929) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2694143421458579445102865654037356044085346163812006630194929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (2694143421458579445102865654037356044085346163812006630194929 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F00AtanP2 * (q11EdgeS000G035082F00AtanDown ^ 2)) = q11EdgeS000G035082F00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00AtanDown ^ 2) 2 q11EdgeS000G035082F00AtanP2 q11EdgeS000G035082F00AtanP3 q11EdgeS000G035082F00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_12aa6edc3aeac134 : q11EdgeS000G035082F00AtanP4 = N3.frac (374881735626718200748993696673079535002302106370513477387538712068902901940656961) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanP4_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G035082F00AtanP4 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP4 = N3.frac (374881735626718200748993696673079535002302106370513477387538712068902901940656961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_12aa6edc3aeac134
  have hBridge2 : q11EdgeS000G035082F00AtanP3 = N3.frac (2694143421458579445102865654037356044085346163812006630194929) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_50d5c542c30d9816
  have hBridge3 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge10 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2694143421458579445102865654037356044085346163812006630194929 : Int) * (139146911274590339409 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (374881735626718200748993696673079535002302106370513477387538712068902901940656961 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00AtanP3 * (q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (374881735626718200748993696673079535002302106370513477387538712068902901940656961) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (374881735626718200748993696673079535002302106370513477387538712068902901940656961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (374881735626718200748993696673079535002302106370513477387538712068902901940656961 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F00AtanP3 * (q11EdgeS000G035082F00AtanDown ^ 2)) = q11EdgeS000G035082F00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00AtanDown ^ 2) 3 q11EdgeS000G035082F00AtanP3 q11EdgeS000G035082F00AtanP4 q11EdgeS000G035082F00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_781dfb58fc49cf05 : q11EdgeS000G035082F00AtanP5 = N3.frac (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanP5_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G035082F00AtanP5 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP5 = N3.frac (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_781dfb58fc49cf05
  have hBridge2 : q11EdgeS000G035082F00AtanP4 = N3.frac (374881735626718200748993696673079535002302106370513477387538712068902901940656961) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_12aa6edc3aeac134
  have hBridge3 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge10 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (374881735626718200748993696673079535002302106370513477387538712068902901940656961 : Int) * (139146911274590339409 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00AtanP4 * (q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F00AtanP4 * (q11EdgeS000G035082F00AtanDown ^ 2)) = q11EdgeS000G035082F00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00AtanDown ^ 2) 4 q11EdgeS000G035082F00AtanP4 q11EdgeS000G035082F00AtanP5 q11EdgeS000G035082F00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df577fb403b612d2 : q11EdgeS000G035082F00AtanP6 = N3.frac (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanP6_exact : (q11EdgeS000G035082F00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G035082F00AtanP6 := by
  have hBridge1 : q11EdgeS000G035082F00AtanP6 = N3.frac (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df577fb403b612d2
  have hBridge2 : q11EdgeS000G035082F00AtanP5 = N3.frac (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_781dfb58fc49cf05
  have hBridge3 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (11796054903 : Int) * (11796054903 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (139146911274590339409 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G035082F00AtanDown ^ 2) = (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanDown) := pow_two q11EdgeS000G035082F00AtanDown
  have hBridge10 : (q11EdgeS000G035082F00AtanDown ^ 2) = N3.frac (139146911274590339409) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (52163635605715389725675917322993971337549219619784402846979278542759359538105093871947510697428476049 : Int) * (139146911274590339409 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G035082F00AtanP5 * (q11EdgeS000G035082F00AtanDown ^ 2)) = N3.frac (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G035082F00AtanP5 * (q11EdgeS000G035082F00AtanDown ^ 2)) = q11EdgeS000G035082F00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G035082F00AtanDown ^ 2) 5 q11EdgeS000G035082F00AtanP5 q11EdgeS000G035082F00AtanP6 q11EdgeS000G035082F00AtanP5_exact hBridge19
def q11EdgeS000G035082F00AtanSeries : QI := ⟨((44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Rat) / (5005 * 2 ^ 507)), ((44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G035082F00AtanShifted : QI := ⟨((44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Rat) / (5005 * 2 ^ 507)), ((44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Rat) / (5005 * 2 ^ 507))⟩
def q11EdgeS000G035082F00AtanPositive : QI := ⟨((61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469 : Rat) / (95462799072265625 * 2 ^ 507)), ((61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483 : Rat) / (95462799072265625 * 2 ^ 507))⟩
def q11EdgeS000G035082F00AtanValue : QI := ⟨((851760167981 : Rat) / 549755813888), ((425880083991 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_2efb88416d41e292 : q11EdgeS000G035082F00AtanSeries.lo = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c6f9369ecdb4b48e : q11EdgeS000G035082F00AtanSeries.hi = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanSeries_exact : atser q11EdgeS000G035082F00AtanRatio = q11EdgeS000G035082F00AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G035082F00AtanRatio q11EdgeS000G035082F00AtanDown q11EdgeS000G035082F00AtanUp q11EdgeS000G035082F00AtanH0 q11EdgeS000G035082F00AtanP6 q11EdgeS000G035082F00AtanSeries
    q11EdgeS000G035082F00AtanDown_exact q11EdgeS000G035082F00AtanUp_exact q11EdgeS000G035082F00AtanH0_exact q11EdgeS000G035082F00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00AtanDown = N3.frac (11796054903) (549755813888) := rfl
  have hBridge5 : q11EdgeS000G035082F00AtanUp = N3.frac (23592109807) (1099511627776) := rfl
  have hBridge6 : q11EdgeS000G035082F00AtanH0 = N3.frac (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693) (((385 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_adf7064753528e9b
  have hBridge7 : q11EdgeS000G035082F00AtanP6 = N3.frac (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_df577fb403b612d2
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (11796054903 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11796054903 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G035082F00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (11796054903 : Int) * (970716478824591383404835253352483071188583294352052144922573398085985583727869139479842130433014895420547895646493723693 : Int) * (((385 * 2 ^ 429 : Nat) : Int) : Int) = (11450624879461716865184159724215805119118586006965416912225588487869561060520447780503582632360330870197586251387154644127539916779 : Int) * 549755813888 * ((385 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanH0) = N3.frac (11450624879461716865184159724215805119118586006965416912225588487869561060520447780503582632360330870197586251387154644127539916779) (((385 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (11796054903 : Int) * (7258408775388540831269727447614061922900849490192052063776453399389972281511954060626264862696501031895378180796537315041 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) = N3.frac (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) / (13 : Rat)) = N3.frac (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((11450624879461716865184159724215805119118586006965416912225588487869561060520447780503582632360330870197586251387154644127539916779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanH0) - ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) / (13 : Rat))) = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((11450624879461716865184159724215805119118586006965416912225588487869561060520447780503582632360330870197586251387154644127539916779 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (85620588422900222802714964173901530797380173611645006158541501817825099740363181949961210884187682798234035172624214440511843696023 : Int) * ((385 * 2 ^ 429 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (44989607219384491494780874286055629338040371133062030405795842927058571679672391059634018166720502346178823788074099822128429355987339342751121260979281943 : Int) * ((385 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanH0) + ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) / (13 : Rat))) = N3.frac (44989607219384491494780874286055629338040371133062030405795842927058571679672391059634018166720502346178823788074099822128429355987339342751121260979281943) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((23592109807 : Int) * 549755813888 - (11796054903 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS000G035082F00AtanUp - q11EdgeS000G035082F00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((44989607219384491494780874286055629338040371133062030405795842927058571679672391059634018166720502346178823788074099822128429355987339342751121260979281943 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 507 : Nat) : Int)) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanH0) + ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F00AtanUp - q11EdgeS000G035082F00AtanDown)) = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G035082F00AtanSeries.lo = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2efb88416d41e292
  have hBridge52 : q11EdgeS000G035082F00AtanSeries.hi = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6f9369ecdb4b48e
  have hInt53 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanH0) - ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) / (13 : Rat))) = q11EdgeS000G035082F00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanH0) + ((q11EdgeS000G035082F00AtanDown * q11EdgeS000G035082F00AtanP6) / (13 : Rat))) + (q11EdgeS000G035082F00AtanUp - q11EdgeS000G035082F00AtanDown)) = q11EdgeS000G035082F00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_f4fe56ea9776a23e : q11EdgeS000G035082F00AtanShifted.lo = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e0495d2418b943fc : q11EdgeS000G035082F00AtanShifted.hi = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanShifted_exact : atanS q11EdgeS000G035082F00AtanReduced = q11EdgeS000G035082F00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G035082F00AtanReduced q11EdgeS000G035082F00AtanRatio q11EdgeS000G035082F00AtanIndex q11EdgeS000G035082F00AtanSeries q11EdgeS000G035082F00AtanShifted
    q11EdgeS000G035082F00AtanIndex_exact q11EdgeS000G035082F00AtanRatio_exact q11EdgeS000G035082F00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00AtanSeries.lo = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_2efb88416d41e292
  have hBridge5 : q11EdgeS000G035082F00AtanSeries.hi = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c6f9369ecdb4b48e
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G035082F00AtanSeries.lo) = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) + (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * 1) * (((5005 * 2 ^ 507 : Nat) : Int) : Int) = (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * 1 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G035082F00AtanSeries.hi) = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G035082F00AtanShifted.lo = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4fe56ea9776a23e
  have hBridge17 : q11EdgeS000G035082F00AtanShifted.hi = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0495d2418b943fc
  have hInt18 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G035082F00AtanSeries.lo) = q11EdgeS000G035082F00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) = (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G035082F00AtanSeries.hi) = q11EdgeS000G035082F00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G035082F00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e1a1dc19426b31a5 : q11EdgeS000G035082F00AtanPositive.lo = N3.frac (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_08849d14325106bf : q11EdgeS000G035082F00AtanPositive.hi = N3.frac (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS000G035082F00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G035082F00AtanPositive_exact : atanP q11EdgeS000G035082F00AtanMagnitude = q11EdgeS000G035082F00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G035082F00AtanMagnitude q11EdgeS000G035082F00AtanReduced q11EdgeS000G035082F00AtanShifted q11EdgeS000G035082F00AtanPositive
    q11EdgeS000G035082F00AtanReduced_exact q11EdgeS000G035082F00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00AtanMagnitude = N3.frac (145332973019190628629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (1 : Int) * 3118394905000000000 < (145332973019190628629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 142214578114190628628 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G035082F00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G035082F00AtanShifted.lo = N3.frac (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_f4fe56ea9776a23e
  have hBridge24 : q11EdgeS000G035082F00AtanShifted.hi = N3.frac (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583) (((5005 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e0495d2418b943fc
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (44989607221291760964303767488944410360393251670204576023964566146058825657080226210121436004696836824429895237739008732072599295878906373790530180407746583 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469 : Int) * 100000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F00AtanShifted.hi) = N3.frac (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 507 : Nat) : Int) - (44989607219384491494714946432969996166482280610648126227081860193377605024930314103234292839920422696077353655693275306373789148904418697631927141333344233 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) = (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483 : Int) * 200000000000000000000 * ((5005 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F00AtanShifted.lo) = N3.frac (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G035082F00AtanPositive.lo = N3.frac (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1a1dc19426b31a5
  have hBridge46 : q11EdgeS000G035082F00AtanPositive.hi = N3.frac (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08849d14325106bf
  have hInt47 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G035082F00AtanShifted.hi) = q11EdgeS000G035082F00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) = (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G035082F00AtanShifted.lo) = q11EdgeS000G035082F00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G035082F00AtanValue_exact : atanI q11EdgeS000G035082F00AtanArgument = q11EdgeS000G035082F00AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G035082F00AtanArgument q11EdgeS000G035082F00AtanMagnitude q11EdgeS000G035082F00AtanPositive q11EdgeS000G035082F00AtanValue
    q11EdgeS000G035082F00AtanMagnitude_exact q11EdgeS000G035082F00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00AtanArgument = N3.frac (145332973019190628629) (3118394905000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (3118394905000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3118394904999999999 rfl
  have hInt7 : (0 : Int) * 3118394905000000000 ≤ (145332973019190628629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145332973019190628629 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G035082F00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G035082F00AtanPositive.lo = N3.frac (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e1a1dc19426b31a5
  have hBridge10 : q11EdgeS000G035082F00AtanPositive.hi = N3.frac (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483) (((95462799072265625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_08849d14325106bf
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1703520335962 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) ≤ (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 29055533376010601410127602122639588646716945741598259907737385750282741144925138009494657652377909142049374282466304746472037130071478646943878448789171749133473697234944 rfl
  have hInt13 : (61971136617528725140225444234778532095222758689034832445527564754118221127070736523623832467425842875338824124098037894050682920086218356571151005446025868006093125358469 : Int) * 1099511627776 < ((1703520335962 : Int)+1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10942806449478143852118526863254292595578692540739482453990820542005221870224754927982800384954000786027256220606054031362758692712106295028556318263628250866526302765055 rfl
  have hBridge14 : (rdn q11EdgeS000G035082F00AtanPositive.lo) = N3.frac (1703520335962) 1099511627776 := root129_rdn_cert (1703520335962 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1703520335964 : Int)-1) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) < (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29055533597286407348973710282933761595505773039156674620972810443262756402232424945582782697663722462344195536137812388607563942246652030587977587412743023354471207927807 rfl
  have hInt17 : (61971136617565103418577688532782440936011356183092194342066548170762629653793125573481404621307294818975806705079942298154620648463978062984712402144828481093335670287483 : Int) * 1099511627776 ≤ (1703520335964 : Int) * ((95462799072265625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10942806228202337913272418702960119646789865243181067740755395849025206612917467991894675339668187465732434966934546389227231880536932911384457179640056976645528792072192 rfl
  have hBridge18 : (rup q11EdgeS000G035082F00AtanPositive.hi) = N3.frac (1703520335964) 1099511627776 := root129_rup_cert (1703520335964 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G035082F00AtanValue.lo = N3.frac (851760167981) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G035082F00AtanValue.hi = N3.frac (425880083991) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1703520335962 : Int) * 549755813888 = (851760167981 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G035082F00AtanPositive.lo) = q11EdgeS000G035082F00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1703520335964 : Int) * 274877906944 = (425880083991 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G035082F00AtanPositive.hi) = q11EdgeS000G035082F00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G035082F00 : EV := ⟨⟨((159257291567 : Rat) / 549755813888), ((159257291569 : Rat) / 549755813888)⟩, ⟨((2345243243183 : Rat) / 2199023255552), ((2345243243185 : Rat) / 2199023255552)⟩, ⟨((851760167981 : Rat) / 549755813888), ((425880083991 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS000G035082F00AtU_exact : edge q11EdgeS000G035082F00U q11EdgeS000G035082Y = q11EdgeS000G035082F00 := by
  refine q11Edge082_exact q11EdgeS000G035082F00U q11EdgeS000G035082Y q11EdgeS000G035082F00LogArgument q11EdgeS000G035082F00AtanArgument q11EdgeS000G035082F00LogValue q11EdgeS000G035082F00AtanValue q11EdgeS000G035082F00
    q11EdgeS000G035082F00LogArgument_exact q11EdgeS000G035082F00AtanArgument_exact q11EdgeS000G035082F00LogValue_exact q11EdgeS000G035082F00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G035082F00U = N3.frac (145332973019190628629) (50037086961665605000) := rfl
  have hBridge5 : q11EdgeS000G035082Y = N3.frac (623678981000000) (10007417392333121) := rfl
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
  have hInt17 : 0 < (50037086961665605000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50037086961665604999 rfl
  have hInt18 : (0 : Int) * 50037086961665605000 ≤ (145332973019190628629 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 145332973019190628629 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G035082F00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (10007417392333121 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10007417392333120 rfl
  have hInt22 : (0 : Int) * 10007417392333121 ≤ (623678981000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 623678981000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G035082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G035082F00LogValue.lo = N3.frac (2345243243183) (1099511627776) := rfl
  have hBridge25 : q11EdgeS000G035082F00LogValue.hi = N3.frac (2345243243185) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (2345243243183 : Int) * (2199023255552 : Int) = (2345243243183 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) = N3.frac (2345243243183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (2345243243185 : Int) * (2199023255552 : Int) = (2345243243185 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) = N3.frac (2345243243185) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G035082F00AtanValue.lo = N3.frac (851760167981) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G035082F00AtanValue.hi = N3.frac (425880083991) (274877906944) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((2345243243183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146219987631 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) - (1 : Rat)) = N3.frac (146219987631) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (6472512815810613584204922880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (145332973019190628629 : Int) * (146219987631 : Int) * (6472512815810613584204922880000 : Int) = (1250034442190735908456676146347 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) - (1 : Rat))) = N3.frac (1250034442190735908456676146347) (6472512815810613584204922880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (5056650637352041862660096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (623678981000000 : Int) * (851760167981 : Int) * (5056650637352041862660096 : Int) = (488258192667995319265625 : Int) * 10007417392333121 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.lo) = N3.frac (488258192667995319265625) (5056650637352041862660096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (6472512815810613584204922880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (5056650637352041862660096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (6472512815810613584204922880000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((1250034442190735908456676146347 : Int) * 5056650637352041862660096 + (488258192667995319265625 : Int) * 6472512815810613584204922880000) * (6472512815810613584204922880000 : Int) = (1875004928805769917116676146347 : Int) * 6472512815810613584204922880000 * 5056650637352041862660096 := rfl
  have hBridge57 : ((q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.lo)) = N3.frac (1875004928805769917116676146347) (6472512815810613584204922880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((2345243243185 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (146219987633 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) - (1 : Rat)) = N3.frac (146219987633) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (50037086961665605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (145332973019190628629 : Int) * (146219987633 : Int) * (110032717868780430931483688960000 : Int) = (21250585517533176389801875745157 : Int) * 50037086961665605000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) - (1 : Rat))) = N3.frac (21250585517533176389801875745157) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (10007417392333121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (623678981000000 : Int) * (425880083991 : Int) * (42981530417492355832610816 : Int) = (4150194637682832705796875 : Int) * 10007417392333121 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.hi) = N3.frac (4150194637682832705796875) (42981530417492355832610816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (42981530417492355832610816 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110032717868780430931483688960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((21250585517533176389801875745157 : Int) * 42981530417492355832610816 + (4150194637682832705796875 : Int) * 110032717868780430931483688960000) * (110032717868780430931483688960000 : Int) = (31875083790001228116641875745157 : Int) * 110032717868780430931483688960000 * 42981530417492355832610816 := rfl
  have hBridge77 : ((q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.hi)) = N3.frac (31875083790001228116641875745157) (110032717868780430931483688960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (6472512815810613584204922880000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (318514583134 : Int) * 6472512815810613584204922880000 ≤ (1875004928805769917116676146347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1864963244100576230802060214272 rfl
  have hInt80 : (1875004928805769917116676146347 : Int) * 1099511627776 < ((318514583134 : Int)+1) * 6472512815810613584204922880000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4607549571710037353402862665727 rfl
  have hBridge81 : (rdn ((q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.lo))) = N3.frac (318514583134) 1099511627776 := root129_rdn_cert (318514583134 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110032717868780430931483688960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((318514583138 : Int)-1) * 110032717868780430931483688960000 < (31875083790001228116641875745157 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34911654843259797394136951160831 rfl
  have hInt84 : (31875083790001228116641875745157 : Int) * 1099511627776 ≤ (318514583138 : Int) * 110032717868780430931483688960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 75121063025520633537346737799168 rfl
  have hBridge85 : (rup ((q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.hi))) = N3.frac (318514583138) 1099511627776 := root129_rup_cert (318514583138 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G035082F00.g.lo = N3.frac (159257291567) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (318514583134 : Int) * 549755813888 = (159257291567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.lo))) = q11EdgeS000G035082F00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G035082F00.g.hi = N3.frac (159257291569) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (318514583138 : Int) * 549755813888 = (159257291569 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G035082F00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) - (1 : Rat))) + (q11EdgeS000G035082Y * q11EdgeS000G035082F00AtanValue.hi))) = q11EdgeS000G035082F00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G035082F00.l.lo = N3.frac (2345243243183) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (2345243243183 : Int) * 2199023255552 = (2345243243183 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.lo) = q11EdgeS000G035082F00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G035082F00.l.hi = N3.frac (2345243243185) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (2345243243185 : Int) * 2199023255552 = (2345243243185 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G035082F00LogValue.hi) = q11EdgeS000G035082F00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G035082F00.a.lo = N3.frac (851760167981) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (851760167981 : Int) * 549755813888 = (851760167981 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G035082F00AtanValue.lo = q11EdgeS000G035082F00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G035082F00.a.hi = N3.frac (425880083991) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (425880083991 : Int) * 274877906944 = (425880083991 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS000G035082F00AtanValue.hi = q11EdgeS000G035082F00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G035082F00_exact : edge (q11EdgeS000G035082X + frequencyEdge 0) q11EdgeS000G035082Y = q11EdgeS000G035082F00 := by
  rw [q11EdgeS000G035082F00U_exact]
  exact q11EdgeS000G035082F00AtU_exact

end Li2Lean.P0.Q11Data
end
