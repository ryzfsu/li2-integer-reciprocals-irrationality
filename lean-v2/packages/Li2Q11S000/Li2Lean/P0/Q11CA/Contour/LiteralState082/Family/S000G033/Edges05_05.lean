/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G033.Coordinates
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
def q11EdgeS000G033082P05U : Rat := ((956701796499617643493 : Rat) / 625412800917267222500)
def q11EdgeS000G033082P05LogArgument : Rat := ((916631308231996460880855666545498445241049 : Rat) / 391141171551181324785275157472864506250000)
def q11EdgeS000G033082P05AtanArgument : Rat := ((956701796499617643493 : Rat) / 36782887412500000000)
theorem q11EdgeS000G033082P05U_exact : q11EdgeS000G033082X - pinnedEdge 5 = q11EdgeS000G033082P05U := by
  have hBridge1 : q11EdgeS000G033082X = N3.frac (3007875994604452926361) (1250825601834534445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1250825601834534445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007875994604452926361 : Int) * 32 - (28 : Int) * 1250825601834534445000) * (625412800917267222500 : Int) = (956701796499617643493 : Int) * 1250825601834534445000 * 32 := rfl
  have hBridge7 : (q11EdgeS000G033082X - pinnedEdge 5) = N3.frac (956701796499617643493) (625412800917267222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G033082P05U = N3.frac (956701796499617643493) (625412800917267222500) := rfl
  have hInt9 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (956701796499617643493 : Int) * 625412800917267222500 = (956701796499617643493 : Int) * 625412800917267222500 := rfl
  have hBridge12 : (q11EdgeS000G033082X - pinnedEdge 5) = q11EdgeS000G033082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G033082P05LogArgument_exact : q11EdgeS000G033082P05U ^ 2 + q11EdgeS000G033082Y ^ 2 = q11EdgeS000G033082P05LogArgument := by
  have hBridge1 : q11EdgeS000G033082P05U = N3.frac (956701796499617643493) (625412800917267222500) := rfl
  have hInt2 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (956701796499617643493 : Int) * (956701796499617643493 : Int) * (391141171551181324785275157472864506250000 : Int) = (915278327425595809935699416545498445241049 : Int) * 625412800917267222500 * 625412800917267222500 := rfl
  have hBridge6 : (q11EdgeS000G033082P05U * q11EdgeS000G033082P05U) = N3.frac (915278327425595809935699416545498445241049) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05U ^ 2) = (q11EdgeS000G033082P05U * q11EdgeS000G033082P05U) := pow_two q11EdgeS000G033082P05U
  have hBridge8 : (q11EdgeS000G033082P05U ^ 2) = N3.frac (915278327425595809935699416545498445241049) (391141171551181324785275157472864506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt10 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (14713154965000000 : Int) * (14713154965000000 : Int) * (62582587448189011965644025195658321 : Int) = (216476929024104151225000000000000 : Int) * 250165120366906889 * 250165120366906889 := rfl
  have hBridge14 : (q11EdgeS000G033082Y * q11EdgeS000G033082Y) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G033082Y ^ 2) = (q11EdgeS000G033082Y * q11EdgeS000G033082Y) := pow_two q11EdgeS000G033082Y
  have hBridge16 : (q11EdgeS000G033082Y ^ 2) = N3.frac (216476929024104151225000000000000) (62582587448189011965644025195658321) := hBridge15.trans hBridge14
  have hInt17 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62582587448189011965644025195658321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((915278327425595809935699416545498445241049 : Int) * 62582587448189011965644025195658321 + (216476929024104151225000000000000 : Int) * 391141171551181324785275157472864506250000) * (391141171551181324785275157472864506250000 : Int) = (916631308231996460880855666545498445241049 : Int) * 391141171551181324785275157472864506250000 * 62582587448189011965644025195658321 := rfl
  have hBridge21 : ((q11EdgeS000G033082P05U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = N3.frac (916631308231996460880855666545498445241049) (391141171551181324785275157472864506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G033082P05LogArgument = N3.frac (916631308231996460880855666545498445241049) (391141171551181324785275157472864506250000) := rfl
  have hInt23 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (916631308231996460880855666545498445241049 : Int) * 391141171551181324785275157472864506250000 = (916631308231996460880855666545498445241049 : Int) * 391141171551181324785275157472864506250000 := rfl
  have hBridge26 : ((q11EdgeS000G033082P05U ^ 2) + (q11EdgeS000G033082Y ^ 2)) = q11EdgeS000G033082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G033082P05AtanArgument_exact : q11EdgeS000G033082P05U / q11EdgeS000G033082Y = q11EdgeS000G033082P05AtanArgument := by
  have hBridge1 : q11EdgeS000G033082P05U = N3.frac (956701796499617643493) (625412800917267222500) := rfl
  have hBridge2 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
  have hInt3 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (14713154965000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (956701796499617643493 : Int) * 250165120366906889 * (36782887412500000000 : Int) = (956701796499617643493 : Int) * 625412800917267222500 * (14713154965000000 : Int) := rfl
  have hBridge8 : (q11EdgeS000G033082P05U / q11EdgeS000G033082Y) = N3.frac (956701796499617643493) (36782887412500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G033082P05AtanArgument = N3.frac (956701796499617643493) (36782887412500000000) := rfl
  have hInt10 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (956701796499617643493 : Int) * 36782887412500000000 = (956701796499617643493 : Int) * 36782887412500000000 := rfl
  have hBridge13 : (q11EdgeS000G033082P05U / q11EdgeS000G033082Y) = q11EdgeS000G033082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G033082P05LogK : Int := 1
def q11EdgeS000G033082P05LogDown : Rat := ((1288341467337 : Rat) / 1099511627776)
def q11EdgeS000G033082P05LogUp : Rat := ((644170733669 : Rat) / 549755813888)
def q11EdgeS000G033082P05LogY : Rat := ((188829839561 : Rat) / 2387853095113)
theorem q11EdgeS000G033082P05LogK_exact : logRed q11EdgeS000G033082P05LogArgument = q11EdgeS000G033082P05LogK := by
  have hBridge1 : q11EdgeS000G033082P05LogArgument = N3.frac (916631308231996460880855666545498445241049) (391141171551181324785275157472864506250000) := rfl
  have hInt2 : (391141171551181324785275157472864506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-23994823180937515287715130203859070468551 : Int) * 916631308231996460880855666545498445241049 + (56231375684418823856441487274607380664171 : Int) * 391141171551181324785275157472864506250000 = 1 := rfl
  have hBridge4 : q11EdgeS000G033082P05LogArgument.num = (916631308231996460880855666545498445241049 : Int) ∧ q11EdgeS000G033082P05LogArgument.den = (391141171551181324785275157472864506250000 : Nat) := N3.canonical hInt2 (-23994823180937515287715130203859070468551) (56231375684418823856441487274607380664171) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 916631308231996460880855666545498445241049 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (916631308231996460880855666545498445241049 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 916631308231996460880855666545498445241049 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 391141171551181324785275157472864506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (391141171551181324785275157472864506250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 391141171551181324785275157472864506250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (782282343102362649570550314945729012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (916631308231996460880855666545498445241049 : Int) * 1 * (782282343102362649570550314945729012500000 : Int) = (916631308231996460880855666545498445241049 : Int) * 391141171551181324785275157472864506250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G033082P05LogArgument / pow2z (1 : Int)) = N3.frac (916631308231996460880855666545498445241049) (782282343102362649570550314945729012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (782282343102362649570550314945729012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782282343102362649570550314945729012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (916631308231996460880855666545498445241049 : Int) * 3 ≤ (4 : Int) * 782282343102362649570550314945729012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 379235447713461215639634260146420714276853 rfl
  have hBridge42 : (q11EdgeS000G033082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (782282343102362649570550314945729012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 782282343102362649570550314945729012499999 rfl
  have hInt45 : (2 : Int) * 782282343102362649570550314945729012500000 ≤ (916631308231996460880855666545498445241049 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1185329238491264083501466369745037310723147 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G033082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G033082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G033082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 916631308231996460880855666545498445241049 : Int) - (Nat.log2 391141171551181324785275157472864506250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G033082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G033082P05LogDown_exact : rdn (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK) = q11EdgeS000G033082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogArgument = N3.frac (916631308231996460880855666545498445241049) (391141171551181324785275157472864506250000) := rfl
  have hInt10 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782282343102362649570550314945729012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916631308231996460880855666545498445241049 : Int) * 1 * (782282343102362649570550314945729012500000 : Int) = (916631308231996460880855666545498445241049 : Int) * 391141171551181324785275157472864506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK) = N3.frac (916631308231996460880855666545498445241049) (782282343102362649570550314945729012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782282343102362649570550314945729012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1288341467337 : Int) * 782282343102362649570550314945729012500000 ≤ (916631308231996460880855666545498445241049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 282440610154795059386464806840971971277024 rfl
  have hInt18 : (916631308231996460880855666545498445241049 : Int) * 1099511627776 < ((1288341467337 : Int)+1) * 782282343102362649570550314945729012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 499841732947567590184085508104757041222975 rfl
  have hBridge19 : (rdn (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK)) = N3.frac (1288341467337) 1099511627776 := root129_rdn_cert (1288341467337 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P05LogDown = N3.frac (1288341467337) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288341467337 : Int) * 1099511627776 = (1288341467337 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK)) = q11EdgeS000G033082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P05LogUp_exact : rup (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK) = q11EdgeS000G033082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G033082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G033082P05LogK]
  have hBridge8 : pow2z q11EdgeS000G033082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogArgument = N3.frac (916631308231996460880855666545498445241049) (391141171551181324785275157472864506250000) := rfl
  have hInt10 : (391141171551181324785275157472864506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (782282343102362649570550314945729012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (916631308231996460880855666545498445241049 : Int) * 1 * (782282343102362649570550314945729012500000 : Int) = (916631308231996460880855666545498445241049 : Int) * 391141171551181324785275157472864506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK) = N3.frac (916631308231996460880855666545498445241049) (782282343102362649570550314945729012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (782282343102362649570550314945729012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1288341467338 : Int)-1) * 782282343102362649570550314945729012500000 < (916631308231996460880855666545498445241049 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 282440610154795059386464806840971971277023 rfl
  have hInt18 : (916631308231996460880855666545498445241049 : Int) * 1099511627776 ≤ (1288341467338 : Int) * 782282343102362649570550314945729012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 499841732947567590184085508104757041222976 rfl
  have hBridge19 : (rup (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK)) = N3.frac (1288341467338) 1099511627776 := root129_rup_cert (1288341467338 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G033082P05LogUp = N3.frac (644170733669) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1288341467338 : Int) * 549755813888 = (644170733669 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G033082P05LogArgument / pow2z q11EdgeS000G033082P05LogK)) = q11EdgeS000G033082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G033082P05LogY_exact : logCoordinate q11EdgeS000G033082P05LogDown = q11EdgeS000G033082P05LogY := by
  have hBridge1 : q11EdgeS000G033082P05LogDown = N3.frac (1288341467337) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1288341467337 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (188829839561 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G033082P05LogDown - (1 : Rat)) = N3.frac (188829839561) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1288341467337 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2387853095113 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G033082P05LogDown + (1 : Rat)) = N3.frac (2387853095113) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (188829839561 : Int) * 1099511627776 * (2387853095113 : Int) = (188829839561 : Int) * 1099511627776 * (2387853095113 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G033082P05LogDown - (1 : Rat)) / (q11EdgeS000G033082P05LogDown + (1 : Rat))) = N3.frac (188829839561) (2387853095113) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G033082P05LogDown = ((q11EdgeS000G033082P05LogDown - (1 : Rat)) / (q11EdgeS000G033082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G033082P05LogDown = N3.frac (188829839561) (2387853095113) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt23 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (188829839561 : Int) * 2387853095113 = (188829839561 : Int) * 2387853095113 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G033082P05LogDown = q11EdgeS000G033082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G033082P05LogH0 : Rat := ((1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612 : Rat) / 1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435)
def q11EdgeS000G033082P05LogH1 : Rat := ((111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537 : Rat) / 332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115)
def q11EdgeS000G033082P05LogH2 : Rat := ((11730896762219870692987766940701657061929607361262607369995473574627139010592 : Rat) / 58392380703427463167846022441118596623820382387956119698228054831583170221835)
def q11EdgeS000G033082P05LogH3 : Rat := ((294029505363434093721717466749257210040679590464845 : Rat) / 2048193428288885510840629192117445958164993808163743)
def q11EdgeS000G033082P05LogH4 : Rat := ((5731016074275069915942268 : Rat) / 51316581634566604420344921)
def q11EdgeS000G033082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P05LogP1 : Rat := ((35656708308633000672721 : Rat) / 5701842403840733824482769)
def q11EdgeS000G033082P05LogP2 : Rat := ((1271400847406937663556361629183801238553543841 : Rat) / 32511006798236277949851257017737237431190377907361)
def q11EdgeS000G033082P05LogP3 : Rat := ((45333969159337992036674869539044149758325334308387277280331566261361 : Rat) / 185372637153737978310622293463868560710540896469701967295962078830422762609)
def q11EdgeS000G033082P05LogP4 : Rat := ((1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281 : Rat) / 1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321)
def q11EdgeS000G033082P05LogP5 : Rat := ((57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601 : Rat) / 6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849)
def q11EdgeS000G033082P05LogP6 : Rat := ((2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321 : Rat) / 34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881)
theorem q11EdgeS000G033082P05LogH6_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 6 0 = q11EdgeS000G033082P05LogH6 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G033082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G033082P05LogH5_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 5 1 = q11EdgeS000G033082P05LogH5 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35656708308633000672721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5701842403840733824482769 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH6)) = q11EdgeS000G033082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 5 0 q11EdgeS000G033082P05LogH6 q11EdgeS000G033082P05LogH5 q11EdgeS000G033082P05LogH6_exact hBridge32
theorem q11EdgeS000G033082P05LogH4_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 4 2 = q11EdgeS000G033082P05LogH4 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH4 = N3.frac (5731016074275069915942268) (51316581634566604420344921) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35656708308633000672721 : Int) * (1 : Int) * (5701842403840733824482769 : Int) = (3241518937148454606611 : Int) * 5701842403840733824482769 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH5) = N3.frac (3241518937148454606611) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51316581634566604420344921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 5701842403840733824482769 + (3241518937148454606611 : Int) * 9) * (51316581634566604420344921 : Int) = (5731016074275069915942268 : Int) * 9 * 5701842403840733824482769 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH5)) = N3.frac (5731016074275069915942268) (51316581634566604420344921) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51316581634566604420344921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51316581634566604420344921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5731016074275069915942268 : Int) * 51316581634566604420344921 = (5731016074275069915942268 : Int) * 51316581634566604420344921 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH5)) = q11EdgeS000G033082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 4 1 q11EdgeS000G033082P05LogH5 q11EdgeS000G033082P05LogH4 q11EdgeS000G033082P05LogH5_exact hBridge32
theorem q11EdgeS000G033082P05LogH3_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 3 3 = q11EdgeS000G033082P05LogH3 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH3 = N3.frac (294029505363434093721717466749257210040679590464845) (2048193428288885510840629192117445958164993808163743) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P05LogH4 = N3.frac (5731016074275069915942268) (51316581634566604420344921) := rfl
  have hInt19 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51316581634566604420344921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (292599061184126501548661313159635136880713401166249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35656708308633000672721 : Int) * (5731016074275069915942268 : Int) * (292599061184126501548661313159635136880713401166249 : Int) = (204349168472513167579450512803153308566598471228 : Int) * 5701842403840733824482769 * 51316581634566604420344921 := rfl
  have hBridge23 : ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH4) = N3.frac (204349168472513167579450512803153308566598471228) (292599061184126501548661313159635136880713401166249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (292599061184126501548661313159635136880713401166249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2048193428288885510840629192117445958164993808163743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 292599061184126501548661313159635136880713401166249 + (204349168472513167579450512803153308566598471228 : Int) * 7) * (2048193428288885510840629192117445958164993808163743 : Int) = (294029505363434093721717466749257210040679590464845 : Int) * 7 * 292599061184126501548661313159635136880713401166249 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH4)) = N3.frac (294029505363434093721717466749257210040679590464845) (2048193428288885510840629192117445958164993808163743) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2048193428288885510840629192117445958164993808163743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2048193428288885510840629192117445958164993808163743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (294029505363434093721717466749257210040679590464845 : Int) * 2048193428288885510840629192117445958164993808163743 = (294029505363434093721717466749257210040679590464845 : Int) * 2048193428288885510840629192117445958164993808163743 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH4)) = q11EdgeS000G033082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 3 2 q11EdgeS000G033082P05LogH4 q11EdgeS000G033082P05LogH3 q11EdgeS000G033082P05LogH4_exact hBridge32
theorem q11EdgeS000G033082P05LogH2_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 2 4 = q11EdgeS000G033082P05LogH2 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH2 = N3.frac (11730896762219870692987766940701657061929607361262607369995473574627139010592) (58392380703427463167846022441118596623820382387956119698228054831583170221835) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P05LogH3 = N3.frac (294029505363434093721717466749257210040679590464845) (2048193428288885510840629192117445958164993808163743) := rfl
  have hInt19 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2048193428288885510840629192117445958164993808163743 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11678476140685492633569204488223719324764076477591223939645610966316634044367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35656708308633000672721 : Int) * (294029505363434093721717466749257210040679590464845 : Int) * (11678476140685492633569204488223719324764076477591223939645610966316634044367 : Int) = (10484124306875611883712490495587547433106176734276686069972521662100993245 : Int) * 5701842403840733824482769 * 2048193428288885510840629192117445958164993808163743 := rfl
  have hBridge23 : ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH3) = N3.frac (10484124306875611883712490495587547433106176734276686069972521662100993245) (11678476140685492633569204488223719324764076477591223939645610966316634044367) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11678476140685492633569204488223719324764076477591223939645610966316634044367 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (58392380703427463167846022441118596623820382387956119698228054831583170221835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11678476140685492633569204488223719324764076477591223939645610966316634044367 + (10484124306875611883712490495587547433106176734276686069972521662100993245 : Int) * 5) * (58392380703427463167846022441118596623820382387956119698228054831583170221835 : Int) = (11730896762219870692987766940701657061929607361262607369995473574627139010592 : Int) * 5 * 11678476140685492633569204488223719324764076477591223939645610966316634044367 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH3)) = N3.frac (11730896762219870692987766940701657061929607361262607369995473574627139010592) (58392380703427463167846022441118596623820382387956119698228054831583170221835) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (58392380703427463167846022441118596623820382387956119698228054831583170221835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (58392380703427463167846022441118596623820382387956119698228054831583170221835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11730896762219870692987766940701657061929607361262607369995473574627139010592 : Int) * 58392380703427463167846022441118596623820382387956119698228054831583170221835 = (11730896762219870692987766940701657061929607361262607369995473574627139010592 : Int) * 58392380703427463167846022441118596623820382387956119698228054831583170221835 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH3)) = q11EdgeS000G033082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 2 3 q11EdgeS000G033082P05LogH3 q11EdgeS000G033082P05LogH2 q11EdgeS000G033082P05LogH3_exact hBridge32
theorem q11EdgeS000G033082P05LogH1_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 1 5 = q11EdgeS000G033082P05LogH1 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH1 = N3.frac (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537) (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P05LogH2 = N3.frac (11730896762219870692987766940701657061929607361262607369995473574627139010592) (58392380703427463167846022441118596623820382387956119698228054831583170221835) := rfl
  have hInt19 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (58392380703427463167846022441118596623820382387956119698228054831583170221835 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35656708308633000672721 : Int) * (11730896762219870692987766940701657061929607361262607369995473574627139010592 : Int) * (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) = (418285164049161229403448405742859407640360014345471251397486256671951592884710623988784318344460832 : Int) * 5701842403840733824482769 * 58392380703427463167846022441118596623820382387956119698228054831583170221835 := rfl
  have hBridge23 : ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH2) = N3.frac (418285164049161229403448405742859407640360014345471251397486256671951592884710623988784318344460832) (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 + (418285164049161229403448405742859407640360014345471251397486256671951592884710623988784318344460832 : Int) * 3) * (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) = (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537 : Int) * 3 * 332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH2)) = N3.frac (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537) (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537 : Int) * 332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 = (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537 : Int) * 332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH2)) = q11EdgeS000G033082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 1 4 q11EdgeS000G033082P05LogH2 q11EdgeS000G033082P05LogH1 q11EdgeS000G033082P05LogH2_exact hBridge32
theorem q11EdgeS000G033082P05LogH0_exact : hsum (q11EdgeS000G033082P05LogY ^ 2) 0 6 = q11EdgeS000G033082P05LogH0 := by
  have hBridge1 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt2 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge6 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge8 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G033082P05LogH0 = N3.frac (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612) (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G033082P05LogH1 = N3.frac (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537) (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115) := rfl
  have hInt19 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (35656708308633000672721 : Int) * (111399669282720536720933971467474492153554028394431132300182162672029994961304101939702065435632814537 : Int) * (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) = (3972145513292149828136404437229126063532044309082687992026446911937300461644169751849049288554776385737939806922263628145177 : Int) * 5701842403840733824482769 * 332944152356014126474591569185194898237741005140256983146354029246074130105258173947139843351865061115 := rfl
  have hBridge23 : ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH1) = N3.frac (3972145513292149828136404437229126063532044309082687992026446911937300461644169751849049288554776385737939806922263628145177) (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 + (3972145513292149828136404437229126063532044309082687992026446911937300461644169751849049288554776385737939806922263628145177 : Int) * 1) * (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) = (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612 : Int) * 1 * 1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH1)) = N3.frac (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612) (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612 : Int) * 1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 = (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612 : Int) * 1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G033082P05LogY ^ 2) * q11EdgeS000G033082P05LogH1)) = q11EdgeS000G033082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 0 5 q11EdgeS000G033082P05LogH1 q11EdgeS000G033082P05LogH0 q11EdgeS000G033082P05LogH1_exact hBridge32
theorem q11EdgeS000G033082P05LogP0_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P05LogP0 := by
  have hBridge1 : q11EdgeS000G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G033082P05LogP1_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P05LogP1 := by
  have hBridge1 : q11EdgeS000G033082P05LogP1 = N3.frac (35656708308633000672721) (5701842403840733824482769) := rfl
  have hBridge2 : q11EdgeS000G033082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt4 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge8 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge10 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (35656708308633000672721 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 1 * 5701842403840733824482769 := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogP0 * (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (35656708308633000672721 : Int) * 5701842403840733824482769 = (35656708308633000672721 : Int) * 5701842403840733824482769 := rfl
  have hBridge19 : (q11EdgeS000G033082P05LogP0 * (q11EdgeS000G033082P05LogY ^ 2)) = q11EdgeS000G033082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 0 q11EdgeS000G033082P05LogP0 q11EdgeS000G033082P05LogP1 q11EdgeS000G033082P05LogP0_exact hBridge19
theorem q11EdgeS000G033082P05LogP2_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P05LogP2 := by
  have hBridge1 : q11EdgeS000G033082P05LogP2 = N3.frac (1271400847406937663556361629183801238553543841) (32511006798236277949851257017737237431190377907361) := rfl
  have hBridge2 : q11EdgeS000G033082P05LogP1 = N3.frac (35656708308633000672721) (5701842403840733824482769) := rfl
  have hBridge3 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt4 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge8 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge10 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge9.trans hBridge8
  have hInt11 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32511006798236277949851257017737237431190377907361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (35656708308633000672721 : Int) * (35656708308633000672721 : Int) * (32511006798236277949851257017737237431190377907361 : Int) = (1271400847406937663556361629183801238553543841 : Int) * 5701842403840733824482769 * 5701842403840733824482769 := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogP1 * (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (1271400847406937663556361629183801238553543841) (32511006798236277949851257017737237431190377907361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32511006798236277949851257017737237431190377907361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32511006798236277949851257017737237431190377907361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1271400847406937663556361629183801238553543841 : Int) * 32511006798236277949851257017737237431190377907361 = (1271400847406937663556361629183801238553543841 : Int) * 32511006798236277949851257017737237431190377907361 := rfl
  have hBridge19 : (q11EdgeS000G033082P05LogP1 * (q11EdgeS000G033082P05LogY ^ 2)) = q11EdgeS000G033082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 1 q11EdgeS000G033082P05LogP1 q11EdgeS000G033082P05LogP2 q11EdgeS000G033082P05LogP1_exact hBridge19
theorem q11EdgeS000G033082P05LogP3_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P05LogP3 := by
  have hBridge1 : q11EdgeS000G033082P05LogP3 = N3.frac (45333969159337992036674869539044149758325334308387277280331566261361) (185372637153737978310622293463868560710540896469701967295962078830422762609) := rfl
  have hBridge2 : q11EdgeS000G033082P05LogP2 = N3.frac (1271400847406937663556361629183801238553543841) (32511006798236277949851257017737237431190377907361) := rfl
  have hBridge3 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt4 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge8 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge10 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge9.trans hBridge8
  have hInt11 : (32511006798236277949851257017737237431190377907361 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (185372637153737978310622293463868560710540896469701967295962078830422762609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1271400847406937663556361629183801238553543841 : Int) * (35656708308633000672721 : Int) * (185372637153737978310622293463868560710540896469701967295962078830422762609 : Int) = (45333969159337992036674869539044149758325334308387277280331566261361 : Int) * 32511006798236277949851257017737237431190377907361 * 5701842403840733824482769 := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogP2 * (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (45333969159337992036674869539044149758325334308387277280331566261361) (185372637153737978310622293463868560710540896469701967295962078830422762609) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (185372637153737978310622293463868560710540896469701967295962078830422762609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (185372637153737978310622293463868560710540896469701967295962078830422762609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (45333969159337992036674869539044149758325334308387277280331566261361 : Int) * 185372637153737978310622293463868560710540896469701967295962078830422762609 = (45333969159337992036674869539044149758325334308387277280331566261361 : Int) * 185372637153737978310622293463868560710540896469701967295962078830422762609 := rfl
  have hBridge19 : (q11EdgeS000G033082P05LogP2 * (q11EdgeS000G033082P05LogY ^ 2)) = q11EdgeS000G033082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 2 q11EdgeS000G033082P05LogP2 q11EdgeS000G033082P05LogP3 q11EdgeS000G033082P05LogP2_exact hBridge19
theorem q11EdgeS000G033082P05LogP4_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P05LogP4 := by
  have hBridge1 : q11EdgeS000G033082P05LogP4 = N3.frac (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281) (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321) := rfl
  have hBridge2 : q11EdgeS000G033082P05LogP3 = N3.frac (45333969159337992036674869539044149758325334308387277280331566261361) (185372637153737978310622293463868560710540896469701967295962078830422762609) := rfl
  have hBridge3 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt4 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge8 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge10 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge9.trans hBridge8
  have hInt11 : (185372637153737978310622293463868560710540896469701967295962078830422762609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (45333969159337992036674869539044149758325334308387277280331566261361 : Int) * (35656708308633000672721 : Int) * (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 : Int) = (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281 : Int) * 185372637153737978310622293463868560710540896469701967295962078830422762609 * 5701842403840733824482769 := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogP3 * (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281) (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281 : Int) * 1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 = (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281 : Int) * 1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 := rfl
  have hBridge19 : (q11EdgeS000G033082P05LogP3 * (q11EdgeS000G033082P05LogY ^ 2)) = q11EdgeS000G033082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 3 q11EdgeS000G033082P05LogP3 q11EdgeS000G033082P05LogP4 q11EdgeS000G033082P05LogP3_exact hBridge19
theorem q11EdgeS000G033082P05LogP5_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P05LogP5 := by
  have hBridge1 : q11EdgeS000G033082P05LogP5 = N3.frac (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601) (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849) := rfl
  have hBridge2 : q11EdgeS000G033082P05LogP4 = N3.frac (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281) (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321) := rfl
  have hBridge3 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt4 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge8 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge10 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge9.trans hBridge8
  have hInt11 : (1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1616460114787079189409116677185880198388644997973089470070684571497170708832561099909033281 : Int) * (35656708308633000672721 : Int) * (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 : Int) = (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601 : Int) * 1056965563034965480871719267254586978532511127429387248083663584908171841603994203006793153497984321 * 5701842403840733824482769 := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogP4 * (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601) (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601 : Int) * 6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 = (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601 : Int) * 6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 := rfl
  have hBridge19 : (q11EdgeS000G033082P05LogP4 * (q11EdgeS000G033082P05LogY ^ 2)) = q11EdgeS000G033082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 4 q11EdgeS000G033082P05LogP4 q11EdgeS000G033082P05LogP5 q11EdgeS000G033082P05LogP4_exact hBridge19
theorem q11EdgeS000G033082P05LogP6_exact : (q11EdgeS000G033082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P05LogP6 := by
  have hBridge1 : q11EdgeS000G033082P05LogP6 = N3.frac (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321) (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881) := rfl
  have hBridge2 : q11EdgeS000G033082P05LogP5 = N3.frac (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601) (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849) := rfl
  have hBridge3 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hInt4 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge8 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge10 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge9.trans hBridge8
  have hInt11 : (6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (57637646805502300524144842240929798765326128670832227691821313223760051541302935032883232627672952306777777827601 : Int) * (35656708308633000672721 : Int) * (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 : Int) = (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321 : Int) * 6026651066712162250632624103886400073696708591381690288956335415552578077707751867333704851431946959815729221407441896664849 * 5701842403840733824482769 := rfl
  have hBridge15 : (q11EdgeS000G033082P05LogP5 * (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321) (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321 : Int) * 34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 = (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321 : Int) * 34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 := rfl
  have hBridge19 : (q11EdgeS000G033082P05LogP5 * (q11EdgeS000G033082P05LogY ^ 2)) = q11EdgeS000G033082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05LogY ^ 2) 5 q11EdgeS000G033082P05LogP5 q11EdgeS000G033082P05LogP6 q11EdgeS000G033082P05LogP5_exact hBridge19
def q11EdgeS000G033082P05LogPositive : QI := ⟨((468192271691 : Rat) / 549755813888), ((117048067923 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P05LogPositive_exact : logPos q11EdgeS000G033082P05LogArgument q11EdgeS000G033082P05LogK = q11EdgeS000G033082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G033082P05LogArgument q11EdgeS000G033082P05LogK q11EdgeS000G033082P05LogDown q11EdgeS000G033082P05LogUp q11EdgeS000G033082P05LogY q11EdgeS000G033082P05LogH0 q11EdgeS000G033082P05LogP6 q11EdgeS000G033082P05LogPositive
    q11EdgeS000G033082P05LogDown_exact q11EdgeS000G033082P05LogUp_exact q11EdgeS000G033082P05LogY_exact q11EdgeS000G033082P05LogH0_exact q11EdgeS000G033082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05LogDown = N3.frac (1288341467337) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P05LogUp = N3.frac (644170733669) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G033082P05LogY = N3.frac (188829839561) (2387853095113) := rfl
  have hBridge7 : q11EdgeS000G033082P05LogH0 = N3.frac (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612) (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435) := rfl
  have hBridge8 : q11EdgeS000G033082P05LogP6 = N3.frac (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321) (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1288341467337 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1288341467336 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G033082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2387853095113 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2387853095112 rfl
  have hInt15 : (0 : Int) * 2387853095113 ≤ (188829839561 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 188829839561 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS000G033082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (188829839561 : Int) * (1902367231527623258777412997161445149277995250594315129013272102810999394939586007961966077489618068727692644550266461077572612 : Int) * (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) = (359223699115464840894590881264631835953065538157444515710251187413438112852510101171218523002489073561016873468146616845077287499287703332 : Int) * 2387853095113 * 1898395086014331108949276592724216023214463206285232441021245655899062094477941838210117028201063292341954704743344197449427435 := rfl
  have hBridge21 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0) = N3.frac (359223699115464840894590881264631835953065538157444515710251187413438112852510101171218523002489073561016873468146616845077287499287703332) (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (359223699115464840894590881264631835953065538157444515710251187413438112852510101171218523002489073561016873468146616845077287499287703332 : Int) * (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) = (718447398230929681789181762529263671906131076314889031420502374826876225705020202342437046004978147122033746936293233690154574998575406664 : Int) * 1 * 4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) = N3.frac (718447398230929681789181762529263671906131076314889031420502374826876225705020202342437046004978147122033746936293233690154574998575406664) (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (82053830782753802666263555557913693848745141261831792963364784914730218280082060148503560117927250854350183203985826616654468361504816517581503688580745985712553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (188829839561 : Int) * (2055168759739808208414326503803607689322123294285727085070708088576965229131650334558522204821709673733529070706165250541832910961572321 : Int) * (82053830782753802666263555557913693848745141261831792963364784914730218280082060148503560117927250854350183203985826616654468361504816517581503688580745985712553 : Int) = (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * 2387853095113 * 34363014605331397916613085275807729374816865709436571154809024118058987441495597771526458820844990469396819941699129511668081376122647663163568486881 := rfl
  have hBridge31 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) = N3.frac (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081) (82053830782753802666263555557913693848745141261831792963364784914730218280082060148503560117927250854350183203985826616654468361504816517581503688580745985712553) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2387853095113 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (188829839561 : Int) * (188829839561 : Int) * (5701842403840733824482769 : Int) = (35656708308633000672721 : Int) * 2387853095113 * 2387853095113 := rfl
  have hBridge36 : (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) = N3.frac (35656708308633000672721) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS000G033082P05LogY ^ 2) = (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogY) := pow_two q11EdgeS000G033082P05LogY
  have hBridge38 : (q11EdgeS000G033082P05LogY ^ 2) = N3.frac (35656708308633000672721) (5701842403840733824482769) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5701842403840733824482769 - (35656708308633000672721 : Int) * 1) * (5701842403840733824482769 : Int) = (5666185695532100823810048 : Int) * 1 * 5701842403840733824482769 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2)) = N3.frac (5666185695532100823810048) (5701842403840733824482769) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (82053830782753802666263555557913693848745141261831792963364784914730218280082060148503560117927250854350183203985826616654468361504816517581503688580745985712553 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5701842403840733824482769 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (81540703743701337902665726482133296784290084848171774018731434256222027539801686642473886057129374775933890096185694830783511327056405302152289967171732007550976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5666185695532100823810048 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * 5701842403840733824482769 * (81540703743701337902665726482133296784290084848171774018731434256222027539801686642473886057129374775933890096185694830783511327056405302152289967171732007550976 : Int) = (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * 82053830782753802666263555557913693848745141261831792963364784914730218280082060148503560117927250854350183203985826616654468361504816517581503688580745985712553 * (5666185695532100823810048 : Int) := rfl
  have hBridge49 : ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))) = N3.frac (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081) (81540703743701337902665726482133296784290084848171774018731434256222027539801686642473886057129374775933890096185694830783511327056405302152289967171732007550976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (81540703743701337902665726482133296784290084848171774018731434256222027539801686642473886057129374775933890096185694830783511327056405302152289967171732007550976 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * (40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 : Int) = (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * 1 * 81540703743701337902665726482133296784290084848171774018731434256222027539801686642473886057129374775933890096185694830783511327056405302152289967171732007550976 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2)))) = N3.frac (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081) (40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS000G033082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G033082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS000G033082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS000G033082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((644170733669 : Int) * 1099511627776 - (1288341467337 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS000G033082P05LogUp - q11EdgeS000G033082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1288341467337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1288341467337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1288341467337 : Int) = (1 : Int) * 1099511627776 * (1288341467337 : Int) := rfl
  have hBridge76 : ((q11EdgeS000G033082P05LogUp - q11EdgeS000G033082P05LogDown) / q11EdgeS000G033082P05LogDown) = N3.frac (1) (1288341467337) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((718447398230929681789181762529263671906131076314889031420502374826876225705020202342437046004978147122033746936293233690154574998575406664 : Int) * 40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 - (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * 4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155) * (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) = (678476061808017338889951395425209637555332346808718901456927012836278818340683666424502980008951300519637519797839175711708194674338105116686614013860889433829807 : Int) * 4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 * 40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) = N3.frac (678476061808017338889951395425209637555332346808718901456927012836278818340683666424502980008951300519637519797839175711708194674338105116686614013860889433829807) (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS000G033082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((678476061808017338889951395425209637555332346808718901456927012836278818340683666424502980008951300519637519797839175711708194674338105116686614013860889433829807 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240) * (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 : Int) = (347686841878994581608633988163545561314173962407075900125017228000415087871122371284364902052197647401243872473160928682063435012646430168927548865750598368992867520290348665983 : Int) * 4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogK : Rat) * L2.lo)) = N3.frac (347686841878994581608633988163545561314173962407075900125017228000415087871122371284364902052197647401243872473160928682063435012646430168927548865750598368992867520290348665983) (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((718447398230929681789181762529263671906131076314889031420502374826876225705020202342437046004978147122033746936293233690154574998575406664 : Int) * 40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 + (388077187172447340099788123927105296227682474507834633566134006706653321017205136021837721701739418300823950287774609233367676895743299610728391081 : Int) * 4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155) * (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) = (678476061808098835099257609366630593061357038920926714776573658109327706482092063621916593087515886441194885075682348741268627342277112328834720106779142395956817 : Int) * 4533088581886630397578931725258841967459084226515050079397217666029281189012929844276024633819854489096346492105846504165904300954446625155 * 40770351871850668951332863241066648392145042424085887009365717128111013769900843321236943028564687387966945048092847415391755663528202651076144983585866003775488 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) = N3.frac (678476061808098835099257609366630593061357038920926714776573658109327706482092063621916593087515886441194885075682348741268627342277112328834720106779142395956817) (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1288341467337 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((678476061808098835099257609366630593061357038920926714776573658109327706482092063621916593087515886441194885075682348741268627342277112328834720106779142395956817 : Int) * 1288341467337 + (1 : Int) * 4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240) * (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) = (678476061811421624169606255004986388575145383818645168190289557184367835039999555954323808567376434468782580109051538591155165224865014064235695439612131568160337 : Int) * 4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 * 1288341467337 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogUp - q11EdgeS000G033082P05LogDown) / q11EdgeS000G033082P05LogDown)) = N3.frac (678476061811421624169606255004986388575145383818645168190289557184367835039999555954323808567376434468782580109051538591155165224865014064235695439612131568160337) (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS000G033082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((678476061811421624169606255004986388575145383818645168190289557184367835039999555954323808567376434468782580109051538591155165224865014064235695439612131568160337 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240) * (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 : Int) = (347686841879319239552734916138849313379804206438051076441711275337243132269935551237775287661277458735651196246469840487710665140036019280843634659285993363031785559924720989057 : Int) * 4280886946544320239889950640311998081175229454529018135983400298451656445839588548729879017999292175736529230049748978616134344670461278362995223276515930396426240 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogUp - q11EdgeS000G033082P05LogDown) / q11EdgeS000G033082P05LogDown)) + ((q11EdgeS000G033082P05LogK : Rat) * L2.hi)) = N3.frac (347686841879319239552734916138849313379804206438051076441711275337243132269935551237775287661277458735651196246469840487710665140036019280843634659285993363031785559924720989057) (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (936384543382 : Int) * 408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 ≤ (347686841878994581608633988163545561314173962407075900125017228000415087871122371284364902052197647401243872473160928682063435012646430168927548865750598368992867520290348665983 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 139782485811084330283177571293199831877998472022089315182226399151774984801198259126185150518981113945939188489608756090806320060161353283667957250153044200361969877558449143808 rfl
  have hInt114 : (347686841878994581608633988163545561314173962407075900125017228000415087871122371284364902052197647401243872473160928682063435012646430168927548865750598368992867520290348665983 : Int) * 1099511627776 < ((936384543382 : Int)+1) * 408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268474707424725018766385897669660092550486392644755828706571389320558584328706349479188138398492886578250687117857844195308786967890144973301039110293497623638030122441550856191 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogK : Rat) * L2.lo))) = N3.frac (936384543382) 1099511627776 := root129_rdn_cert (936384543382 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((936384543384 : Int)-1) * 408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 < (347686841879319239552734916138849313379804206438051076441711275337243132269935551237775287661277458735651196246469840487710665140036019280843634659285993363031785559924720989057 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 88490477164095916191978464051771905283137483972120241578829460225320228768358574104000427394678351628493353996551502396486179190771584195269768656559092828601566700694753247231 rfl
  have hInt118 : (347686841879319239552734916138849313379804206438051076441711275337243132269935551237775287661277458735651196246469840487710665140036019280843634659285993363031785559924720989057 : Int) * 1099511627776 ≤ (936384543384 : Int) * 408257193235809349049563468962859924428484864666845143888797788472333569129904608605373288917474000524189875607466600286115107028051498256968996360446541824000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 319766716071713432857585004911088019145347380694724902309968328247013340361546034501372861522795648895696521610915097889628927837279914061699227703887448995398433299305246752768 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogUp - q11EdgeS000G033082P05LogDown) / q11EdgeS000G033082P05LogDown)) + ((q11EdgeS000G033082P05LogK : Rat) * L2.hi))) = N3.frac (936384543384) 1099511627776 := root129_rup_cert (936384543384 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS000G033082P05LogPositive.lo = N3.frac (468192271691) (549755813888) := rfl
  have hBridge121 : q11EdgeS000G033082P05LogPositive.hi = N3.frac (117048067923) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (936384543382 : Int) * 549755813888 = (468192271691 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) - ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogK : Rat) * L2.lo))) = q11EdgeS000G033082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (936384543384 : Int) * 137438953472 = (117048067923 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogH0)) + ((2 : Rat) * ((q11EdgeS000G033082P05LogY * q11EdgeS000G033082P05LogP6) / ((1 : Rat) - (q11EdgeS000G033082P05LogY ^ 2))))) + ((q11EdgeS000G033082P05LogUp - q11EdgeS000G033082P05LogDown) / q11EdgeS000G033082P05LogDown)) + ((q11EdgeS000G033082P05LogK : Rat) * L2.hi))) = q11EdgeS000G033082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS000G033082P05LogValue : QI := ⟨((468192271691 : Rat) / 549755813888), ((117048067923 : Rat) / 137438953472)⟩
theorem q11EdgeS000G033082P05LogValue_exact : logI q11EdgeS000G033082P05LogArgument = q11EdgeS000G033082P05LogValue := by
  refine q11LogI082_exact q11EdgeS000G033082P05LogArgument q11EdgeS000G033082P05LogK q11EdgeS000G033082P05LogPositive q11EdgeS000G033082P05LogValue q11EdgeS000G033082P05LogK_exact q11EdgeS000G033082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05LogArgument = N3.frac (916631308231996460880855666545498445241049) (391141171551181324785275157472864506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (391141171551181324785275157472864506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 391141171551181324785275157472864506249999 rfl
  have hInt7 : (0 : Int) * 391141171551181324785275157472864506250000 < (916631308231996460880855666545498445241049 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 916631308231996460880855666545498445241048 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G033082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P05LogPositive.lo = N3.frac (468192271691) (549755813888) := rfl
  have hBridge10 : q11EdgeS000G033082P05LogPositive.hi = N3.frac (117048067923) (137438953472) := rfl
  have hBridge11 : q11EdgeS000G033082P05LogValue.lo = N3.frac (468192271691) (549755813888) := rfl
  have hBridge12 : q11EdgeS000G033082P05LogValue.hi = N3.frac (117048067923) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (468192271691 : Int) * 549755813888 = (468192271691 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS000G033082P05LogPositive.lo = q11EdgeS000G033082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (117048067923 : Int) * 137438953472 = (117048067923 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS000G033082P05LogPositive.hi = q11EdgeS000G033082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G033082P05AtanMagnitude : Rat := ((956701796499617643493 : Rat) / 36782887412500000000)
def q11EdgeS000G033082P05AtanReduced : Rat := ((36782887412500000000 : Rat) / 956701796499617643493)
def q11EdgeS000G033082P05AtanRatio : Rat := ((36782887412500000000 : Rat) / 956701796499617643493)
def q11EdgeS000G033082P05AtanDown : Rat := ((42273582595 : Rat) / 1099511627776)
def q11EdgeS000G033082P05AtanUp : Rat := ((10568395649 : Rat) / 274877906944)
def q11EdgeS000G033082P05AtanIndex : Nat := 0
theorem q11EdgeS000G033082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G033082P05AtanArgument = q11EdgeS000G033082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS000G033082P05AtanArgument = N3.frac (956701796499617643493) (36782887412500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt5 : (0 : Int) * 36782887412500000000 ≤ (956701796499617643493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956701796499617643493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G033082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G033082P05AtanMagnitude = N3.frac (956701796499617643493) (36782887412500000000) := rfl
  have hInt8 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956701796499617643493 : Int) * 36782887412500000000 = (956701796499617643493 : Int) * 36782887412500000000 := rfl
  have hBridge11 : q11EdgeS000G033082P05AtanArgument = q11EdgeS000G033082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G033082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS000G033082P05AtanMagnitude = q11EdgeS000G033082P05AtanReduced := by
  have hBridge1 : q11EdgeS000G033082P05AtanMagnitude = N3.frac (956701796499617643493) (36782887412500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt5 : (1 : Int) * 36782887412500000000 < (956701796499617643493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919918909087117643492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (36782887412500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 36782887412500000000 * (956701796499617643493 : Int) = (36782887412500000000 : Int) * 1 * (956701796499617643493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G033082P05AtanMagnitude) = N3.frac (36782887412500000000) (956701796499617643493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G033082P05AtanReduced = N3.frac (36782887412500000000) (956701796499617643493) := rfl
  have hInt14 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (36782887412500000000 : Int) * 956701796499617643493 = (36782887412500000000 : Int) * 956701796499617643493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G033082P05AtanMagnitude) = q11EdgeS000G033082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G033082P05AtanIndex_exact : atIdx q11EdgeS000G033082P05AtanReduced = q11EdgeS000G033082P05AtanIndex := by
  have hBridge1 : q11EdgeS000G033082P05AtanReduced = N3.frac (36782887412500000000) (956701796499617643493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (956701796499617643493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 956701796499617643492 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (36782887412500000000 : Int) * 8 < (1 : Int) * 956701796499617643493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 662438697199617643492 rfl
  have hBridge13 : q11EdgeS000G033082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G033082P05AtanIndex]
theorem q11EdgeS000G033082P05AtanRatio_exact : (q11EdgeS000G033082P05AtanReduced - (q11EdgeS000G033082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS000G033082P05AtanReduced * ((q11EdgeS000G033082P05AtanIndex : Rat) / 4)) = q11EdgeS000G033082P05AtanRatio := by
  have hBridge1 : q11EdgeS000G033082P05AtanReduced = N3.frac (36782887412500000000) (956701796499617643493) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G033082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G033082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G033082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((36782887412500000000 : Int) * 1 - (0 : Int) * 956701796499617643493) * (956701796499617643493 : Int) = (36782887412500000000 : Int) * 956701796499617643493 * 1 := rfl
  have hBridge16 : (q11EdgeS000G033082P05AtanReduced - ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (36782887412500000000) (956701796499617643493) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36782887412500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 956701796499617643493 * 1 := rfl
  have hBridge22 : (q11EdgeS000G033082P05AtanReduced * ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G033082P05AtanReduced * ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (36782887412500000000 : Int) * 1 * (956701796499617643493 : Int) = (36782887412500000000 : Int) * 956701796499617643493 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P05AtanReduced - ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P05AtanReduced * ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (36782887412500000000) (956701796499617643493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G033082P05AtanRatio = N3.frac (36782887412500000000) (956701796499617643493) := rfl
  have hInt35 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (956701796499617643493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (36782887412500000000 : Int) * 956701796499617643493 = (36782887412500000000 : Int) * 956701796499617643493 := rfl
  have hBridge38 : ((q11EdgeS000G033082P05AtanReduced - ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G033082P05AtanReduced * ((q11EdgeS000G033082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G033082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G033082P05AtanDown_exact : rdn q11EdgeS000G033082P05AtanRatio = q11EdgeS000G033082P05AtanDown := by
  have hBridge1 : q11EdgeS000G033082P05AtanRatio = N3.frac (36782887412500000000) (956701796499617643493) := rfl
  have hInt2 : 0 < (956701796499617643493 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (42273582595 : Int) * 956701796499617643493 ≤ (36782887412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 107747431479400195665 rfl
  have hInt4 : (36782887412500000000 : Int) * 1099511627776 < ((42273582595 : Int)+1) * 956701796499617643493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 848954365020217447827 rfl
  have hBridge5 : (rdn q11EdgeS000G033082P05AtanRatio) = N3.frac (42273582595) 1099511627776 := root129_rdn_cert (42273582595 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42273582595 : Int) * 1099511627776 = (42273582595 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G033082P05AtanRatio) = q11EdgeS000G033082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G033082P05AtanUp_exact : rup q11EdgeS000G033082P05AtanRatio = q11EdgeS000G033082P05AtanUp := by
  have hBridge1 : q11EdgeS000G033082P05AtanRatio = N3.frac (36782887412500000000) (956701796499617643493) := rfl
  have hInt2 : 0 < (956701796499617643493 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((42273582596 : Int)-1) * 956701796499617643493 < (36782887412500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107747431479400195664 rfl
  have hInt4 : (36782887412500000000 : Int) * 1099511627776 ≤ (42273582596 : Int) * 956701796499617643493 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 848954365020217447828 rfl
  have hBridge5 : (rup q11EdgeS000G033082P05AtanRatio) = N3.frac (42273582596) 1099511627776 := root129_rup_cert (42273582596 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G033082P05AtanUp = N3.frac (10568395649) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (42273582596 : Int) * 274877906944 = (10568395649 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G033082P05AtanRatio) = q11EdgeS000G033082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G033082P05AtanH0 : Rat := ((1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS000G033082P05AtanH1 : Rat := ((492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191 : Rat) / (693 * 2 ^ 320))
def q11EdgeS000G033082P05AtanH2 : Rat := ((1223133666943376301265313614677318332339864578480710012402759478568879024893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G033082P05AtanH3 : Rat := ((144522511113801069244826306597443101335103644937199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G033082P05AtanH4 : Rat := ((13282100513692174339361711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G033082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G033082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G033082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G033082P05AtanP1 : Rat := ((1787055785416286934025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G033082P05AtanP2 : Rat := ((3193568380189822172511873980689934702700625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G033082P05AtanP3 : Rat := ((5707084849940741901097018998087858754061992000930318068701265625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G033082P05AtanP4 : Rat := ((10198878998948244575949684295729339747490547112191973451413981228465599805668375390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G033082P05AtanP5 : Rat := ((18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G033082P05AtanP6 : Rat := ((32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G033082P05AtanH6_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 6 0 = q11EdgeS000G033082P05AtanH6 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G033082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G033082P05AtanH5_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 5 1 = q11EdgeS000G033082P05AtanH5 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1787055785416286934025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH6)) = q11EdgeS000G033082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P05AtanDown ^ 2) 5 0 q11EdgeS000G033082P05AtanH6 q11EdgeS000G033082P05AtanH5 q11EdgeS000G033082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_58c4a4043f905a7e : q11EdgeS000G033082P05AtanH4 = N3.frac (13282100513692174339361711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanH4_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 4 2 = q11EdgeS000G033082P05AtanH4 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH4 = N3.frac (13282100513692174339361711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58c4a4043f905a7e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1787055785416286934025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1787055785416286934025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH5) = N3.frac (-1787055785416286934025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1787055785416286934025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13282100513692174339361711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH5)) = N3.frac (13282100513692174339361711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13282100513692174339361711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13282100513692174339361711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH5)) = q11EdgeS000G033082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P05AtanDown ^ 2) 4 1 q11EdgeS000G033082P05AtanH5 q11EdgeS000G033082P05AtanH4 q11EdgeS000G033082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9110cedd6e4710a4 : q11EdgeS000G033082P05AtanH3 = N3.frac (144522511113801069244826306597443101335103644937199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanH3_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 3 3 = q11EdgeS000G033082P05AtanH3 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH3 = N3.frac (144522511113801069244826306597443101335103644937199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9110cedd6e4710a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P05AtanH4 = N3.frac (13282100513692174339361711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_58c4a4043f905a7e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1787055785416286934025 : Int) * (13282100513692174339361711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-23735854565474236762641691638416801547668116775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH4) = N3.frac (-23735854565474236762641691638416801547668116775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-23735854565474236762641691638416801547668116775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144522511113801069244826306597443101335103644937199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH4)) = N3.frac (144522511113801069244826306597443101335103644937199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144522511113801069244826306597443101335103644937199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144522511113801069244826306597443101335103644937199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH4)) = q11EdgeS000G033082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P05AtanDown ^ 2) 3 2 q11EdgeS000G033082P05AtanH4 q11EdgeS000G033082P05AtanH3 q11EdgeS000G033082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_bf826b6e3dc54174 : q11EdgeS000G033082P05AtanH2 = N3.frac (1223133666943376301265313614677318332339864578480710012402759478568879024893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanH2_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 2 4 = q11EdgeS000G033082P05AtanH2 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH2 = N3.frac (1223133666943376301265313614677318332339864578480710012402759478568879024893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf826b6e3dc54174
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P05AtanH3 = N3.frac (144522511113801069244826306597443101335103644937199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_9110cedd6e4710a4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1787055785416286934025 : Int) * (144522511113801069244826306597443101335103644937199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-258269789608807827182310667504839825716352410818785115102723785381295975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH3) = N3.frac (-258269789608807827182310667504839825716352410818785115102723785381295975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-258269789608807827182310667504839825716352410818785115102723785381295975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1223133666943376301265313614677318332339864578480710012402759478568879024893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH3)) = N3.frac (1223133666943376301265313614677318332339864578480710012402759478568879024893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1223133666943376301265313614677318332339864578480710012402759478568879024893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1223133666943376301265313614677318332339864578480710012402759478568879024893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH3)) = q11EdgeS000G033082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P05AtanDown ^ 2) 2 3 q11EdgeS000G033082P05AtanH3 q11EdgeS000G033082P05AtanH2 q11EdgeS000G033082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_3b1842d188e0cc6d : q11EdgeS000G033082P05AtanH1 = N3.frac (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanH1_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 1 5 = q11EdgeS000G033082P05AtanH1 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH1 = N3.frac (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b1842d188e0cc6d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P05AtanH2 = N3.frac (1223133666943376301265313614677318332339864578480710012402759478568879024893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_bf826b6e3dc54174
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1787055785416286934025 : Int) * (1223133666943376301265313614677318332339864578480710012402759478568879024893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-437161619169719690144539025736788953365723733873845513646241367961672649836628200011767724736865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH2) = N3.frac (-437161619169719690144539025736788953365723733873845513646241367961672649836628200011767724736865) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-437161619169719690144539025736788953365723733873845513646241367961672649836628200011767724736865 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH2)) = N3.frac (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH2)) = q11EdgeS000G033082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P05AtanDown ^ 2) 1 4 q11EdgeS000G033082P05AtanH2 q11EdgeS000G033082P05AtanH1 q11EdgeS000G033082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1f5fca8fccea291c : q11EdgeS000G033082P05AtanH0 = N3.frac (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanH0_exact : hsum (-q11EdgeS000G033082P05AtanDown ^ 2) 0 6 = q11EdgeS000G033082P05AtanH0 := by
  have hBridge1 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge8 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (-1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G033082P05AtanH0 = N3.frac (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f5fca8fccea291c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G033082P05AtanH1 = N3.frac (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_3b1842d188e0cc6d
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1787055785416286934025 : Int) * (492975843678560509343105475099429749519859020930512944344120370038971084005491338855292474357612191 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-880975333516246641207478821201493129081897628191805067880944874186073284498806011195022399883497082008061245411352698775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH1) = N3.frac (-880975333516246641207478821201493129081897628191805067880944874186073284498806011195022399883497082008061245411352698775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-880975333516246641207478821201493129081897628191805067880944874186073284498806011195022399883497082008061245411352698775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH1)) = N3.frac (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G033082P05AtanDown ^ 2)) * q11EdgeS000G033082P05AtanH1)) = q11EdgeS000G033082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G033082P05AtanDown ^ 2) 0 5 q11EdgeS000G033082P05AtanH1 q11EdgeS000G033082P05AtanH0 q11EdgeS000G033082P05AtanH1_exact hBridge33
theorem q11EdgeS000G033082P05AtanP0_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G033082P05AtanP0 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G033082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_1b4476f1d348be2d : q11EdgeS000G033082P05AtanP1 = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanP1_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G033082P05AtanP1 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP1 = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b4476f1d348be2d
  have hBridge2 : q11EdgeS000G033082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge10 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1787055785416286934025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05AtanP0 * (q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1787055785416286934025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1787055785416286934025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P05AtanP0 * (q11EdgeS000G033082P05AtanDown ^ 2)) = q11EdgeS000G033082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05AtanDown ^ 2) 0 q11EdgeS000G033082P05AtanP0 q11EdgeS000G033082P05AtanP1 q11EdgeS000G033082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_b1ab935a06e2ac51 : q11EdgeS000G033082P05AtanP2 = N3.frac (3193568380189822172511873980689934702700625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanP2_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G033082P05AtanP2 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP2 = N3.frac (3193568380189822172511873980689934702700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1ab935a06e2ac51
  have hBridge2 : q11EdgeS000G033082P05AtanP1 = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_1b4476f1d348be2d
  have hBridge3 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge10 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1787055785416286934025 : Int) * (1787055785416286934025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3193568380189822172511873980689934702700625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05AtanP1 * (q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (3193568380189822172511873980689934702700625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3193568380189822172511873980689934702700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3193568380189822172511873980689934702700625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P05AtanP1 * (q11EdgeS000G033082P05AtanDown ^ 2)) = q11EdgeS000G033082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05AtanDown ^ 2) 1 q11EdgeS000G033082P05AtanP1 q11EdgeS000G033082P05AtanP2 q11EdgeS000G033082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_99e189c3942760bc : q11EdgeS000G033082P05AtanP3 = N3.frac (5707084849940741901097018998087858754061992000930318068701265625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanP3_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G033082P05AtanP3 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP3 = N3.frac (5707084849940741901097018998087858754061992000930318068701265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99e189c3942760bc
  have hBridge2 : q11EdgeS000G033082P05AtanP2 = N3.frac (3193568380189822172511873980689934702700625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_b1ab935a06e2ac51
  have hBridge3 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge10 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3193568380189822172511873980689934702700625 : Int) * (1787055785416286934025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5707084849940741901097018998087858754061992000930318068701265625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05AtanP2 * (q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (5707084849940741901097018998087858754061992000930318068701265625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5707084849940741901097018998087858754061992000930318068701265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5707084849940741901097018998087858754061992000930318068701265625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P05AtanP2 * (q11EdgeS000G033082P05AtanDown ^ 2)) = q11EdgeS000G033082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05AtanDown ^ 2) 2 q11EdgeS000G033082P05AtanP2 q11EdgeS000G033082P05AtanP3 q11EdgeS000G033082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cb8cb43ecd0509d0 : q11EdgeS000G033082P05AtanP4 = N3.frac (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanP4_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G033082P05AtanP4 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP4 = N3.frac (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb8cb43ecd0509d0
  have hBridge2 : q11EdgeS000G033082P05AtanP3 = N3.frac (5707084849940741901097018998087858754061992000930318068701265625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_99e189c3942760bc
  have hBridge3 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge10 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5707084849940741901097018998087858754061992000930318068701265625 : Int) * (1787055785416286934025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05AtanP3 * (q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P05AtanP3 * (q11EdgeS000G033082P05AtanDown ^ 2)) = q11EdgeS000G033082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05AtanDown ^ 2) 3 q11EdgeS000G033082P05AtanP3 q11EdgeS000G033082P05AtanP4 q11EdgeS000G033082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_eb7c17b9bc14f907 : q11EdgeS000G033082P05AtanP5 = N3.frac (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanP5_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G033082P05AtanP5 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP5 = N3.frac (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb7c17b9bc14f907
  have hBridge2 : q11EdgeS000G033082P05AtanP4 = N3.frac (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_cb8cb43ecd0509d0
  have hBridge3 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge10 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10198878998948244575949684295729339747490547112191973451413981228465599805668375390625 : Int) * (1787055785416286934025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05AtanP4 * (q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P05AtanP4 * (q11EdgeS000G033082P05AtanDown ^ 2)) = q11EdgeS000G033082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05AtanDown ^ 2) 4 q11EdgeS000G033082P05AtanP4 q11EdgeS000G033082P05AtanP5 q11EdgeS000G033082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_6a12e5a5820ee7ba : q11EdgeS000G033082P05AtanP6 = N3.frac (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanP6_exact : (q11EdgeS000G033082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G033082P05AtanP6 := by
  have hBridge1 : q11EdgeS000G033082P05AtanP6 = N3.frac (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a12e5a5820ee7ba
  have hBridge2 : q11EdgeS000G033082P05AtanP5 = N3.frac (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_eb7c17b9bc14f907
  have hBridge3 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (42273582595 : Int) * (42273582595 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1787055785416286934025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G033082P05AtanDown ^ 2) = (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanDown) := pow_two q11EdgeS000G033082P05AtanDown
  have hBridge10 : (q11EdgeS000G033082P05AtanDown ^ 2) = N3.frac (1787055785416286934025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (18225965719831129454009881123784697718119279694378117731919985909514180352831393631652364822891042978515625 : Int) * (1787055785416286934025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G033082P05AtanP5 * (q11EdgeS000G033082P05AtanDown ^ 2)) = N3.frac (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G033082P05AtanP5 * (q11EdgeS000G033082P05AtanDown ^ 2)) = q11EdgeS000G033082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G033082P05AtanDown ^ 2) 5 q11EdgeS000G033082P05AtanP5 q11EdgeS000G033082P05AtanP6 q11EdgeS000G033082P05AtanP5_exact hBridge19
def q11EdgeS000G033082P05AtanSeries : QI := ⟨((1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Rat) / (9009 * 2 ^ 520)), ((1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G033082P05AtanShifted : QI := ⟨((1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Rat) / (9009 * 2 ^ 520)), ((1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS000G033082P05AtanPositive : QI := ⟨((4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G033082P05AtanValue : QI := ⟨((1684856054983 : Rat) / 1099511627776), ((1684856054985 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_56e509e355b8c264 : q11EdgeS000G033082P05AtanSeries.lo = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_46388ef71c610d1a : q11EdgeS000G033082P05AtanSeries.hi = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanSeries_exact : atser q11EdgeS000G033082P05AtanRatio = q11EdgeS000G033082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G033082P05AtanRatio q11EdgeS000G033082P05AtanDown q11EdgeS000G033082P05AtanUp q11EdgeS000G033082P05AtanH0 q11EdgeS000G033082P05AtanP6 q11EdgeS000G033082P05AtanSeries
    q11EdgeS000G033082P05AtanDown_exact q11EdgeS000G033082P05AtanUp_exact q11EdgeS000G033082P05AtanH0_exact q11EdgeS000G033082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05AtanDown = N3.frac (42273582595) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G033082P05AtanUp = N3.frac (10568395649) (274877906944) := rfl
  have hBridge6 : q11EdgeS000G033082P05AtanH0 = N3.frac (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_1f5fca8fccea291c
  have hBridge7 : q11EdgeS000G033082P05AtanP6 = N3.frac (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_6a12e5a5820ee7ba
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (42273582595 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 42273582595 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G033082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (42273582595 : Int) * (1788618190180711405990344507376885735781404216802460089323765989208482728773172141867149207423252020103072836931702660210793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (75611298793523721596991406305101365945432538024080083385219299241256673309423675559373989537195631395327849985333298780402177995947835 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanH0) = N3.frac (75611298793523721596991406305101365945432538024080083385219299241256673309423675559373989537195631395327849985333298780402177995947835) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (42273582595 : Int) * (32570817484423140503025502530584390806716411415158735903452795636387260349953542335397591248366411926202052787301398476806640625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) = N3.frac (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) / (13 : Rat)) = N3.frac (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((75611298793523721596991406305101365945432538024080083385219299241256673309423675559373989537195631395327849985333298780402177995947835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanH0) - ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) / (13 : Rat))) = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((75611298793523721596991406305101365945432538024080083385219299241256673309423675559373989537195631395327849985333298780402177995947835 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1376885143114431755983938428618040758385484898700713657250403702018472437809529676328259265801866673386095523162535635668292714305419921875 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1188309867759134734599634472809877387387116977843342277938474097111360597942055227704669388501924397673048346094447474660275097291767225367596957094517734135855 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanH0) + ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) / (13 : Rat))) = N3.frac (1188309867759134734599634472809877387387116977843342277938474097111360597942055227704669388501924397673048346094447474660275097291767225367596957094517734135855) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((10568395649 : Int) * 1099511627776 - (42273582595 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G033082P05AtanUp - q11EdgeS000G033082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((1188309867759134734599634472809877387387116977843342277938474097111360597942055227704669388501924397673048346094447474660275097291767225367596957094517734135855 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanH0) + ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P05AtanUp - q11EdgeS000G033082P05AtanDown)) = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G033082P05AtanSeries.lo = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56e509e355b8c264
  have hBridge52 : q11EdgeS000G033082P05AtanSeries.hi = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46388ef71c610d1a
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanH0) - ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) / (13 : Rat))) = q11EdgeS000G033082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanH0) + ((q11EdgeS000G033082P05AtanDown * q11EdgeS000G033082P05AtanP6) / (13 : Rat))) + (q11EdgeS000G033082P05AtanUp - q11EdgeS000G033082P05AtanDown)) = q11EdgeS000G033082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_76e04d170142c546 : q11EdgeS000G033082P05AtanShifted.lo = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a3a95e4597e33734 : q11EdgeS000G033082P05AtanShifted.hi = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanShifted_exact : atanS q11EdgeS000G033082P05AtanReduced = q11EdgeS000G033082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G033082P05AtanReduced q11EdgeS000G033082P05AtanRatio q11EdgeS000G033082P05AtanIndex q11EdgeS000G033082P05AtanSeries q11EdgeS000G033082P05AtanShifted
    q11EdgeS000G033082P05AtanIndex_exact q11EdgeS000G033082P05AtanRatio_exact q11EdgeS000G033082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05AtanSeries.lo = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_56e509e355b8c264
  have hBridge5 : q11EdgeS000G033082P05AtanSeries.hi = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_46388ef71c610d1a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G033082P05AtanSeries.lo) = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G033082P05AtanSeries.hi) = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G033082P05AtanShifted.lo = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76e04d170142c546
  have hBridge17 : q11EdgeS000G033082P05AtanShifted.hi = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a95e4597e33734
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G033082P05AtanSeries.lo) = q11EdgeS000G033082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G033082P05AtanSeries.hi) = q11EdgeS000G033082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G033082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_84137f8afa818105 : q11EdgeS000G033082P05AtanPositive.lo = N3.frac (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5ba0467f0664c4b4 : q11EdgeS000G033082P05AtanPositive.hi = N3.frac (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G033082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G033082P05AtanPositive_exact : atanP q11EdgeS000G033082P05AtanMagnitude = q11EdgeS000G033082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G033082P05AtanMagnitude q11EdgeS000G033082P05AtanReduced q11EdgeS000G033082P05AtanShifted q11EdgeS000G033082P05AtanPositive
    q11EdgeS000G033082P05AtanReduced_exact q11EdgeS000G033082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05AtanMagnitude = N3.frac (956701796499617643493) (36782887412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt7 : (1 : Int) * 36782887412500000000 < (956701796499617643493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 919918909087117643492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G033082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G033082P05AtanShifted.lo = N3.frac (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_76e04d170142c546
  have hBridge24 : q11EdgeS000G033082P05AtanShifted.hi = N3.frac (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a3a95e4597e33734
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1188309867787258567289431246822394196830323613091831398605742822209450742991320201699696656973588235355547345262626355482747849557432316180491665256842102331439 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P05AtanShifted.hi) = N3.frac (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (1188309867759134732691271664453274973593378315778737786816192027512171468992995696707066589697916266282081003693060265347146702188492834331343255067205722417105 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P05AtanShifted.lo) = N3.frac (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G033082P05AtanPositive.lo = N3.frac (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84137f8afa818105
  have hBridge46 : q11EdgeS000G033082P05AtanPositive.hi = N3.frac (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ba0467f0664c4b4
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G033082P05AtanShifted.hi) = q11EdgeS000G033082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G033082P05AtanShifted.lo) = q11EdgeS000G033082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G033082P05AtanValue_exact : atanI q11EdgeS000G033082P05AtanArgument = q11EdgeS000G033082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G033082P05AtanArgument q11EdgeS000G033082P05AtanMagnitude q11EdgeS000G033082P05AtanPositive q11EdgeS000G033082P05AtanValue
    q11EdgeS000G033082P05AtanMagnitude_exact q11EdgeS000G033082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05AtanArgument = N3.frac (956701796499617643493) (36782887412500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (36782887412500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 36782887412499999999 rfl
  have hInt7 : (0 : Int) * 36782887412500000000 ≤ (956701796499617643493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956701796499617643493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G033082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G033082P05AtanPositive.lo = N3.frac (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_84137f8afa818105
  have hBridge10 : q11EdgeS000G033082P05AtanPositive.hi = N3.frac (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5ba0467f0664c4b4
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1684856054983 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 440740784970697076919726648311258846288884931510053300794755439888341065405273848393748630289487518747066769299797483261650401837159257057974887528444606400112748749737951232 rfl
  have hInt13 : (4518948535608017872848247514442709151069273974562753319370435300801914374078887485358404781671249954565948480008356404987893406877744271008177454410138529301544064177142093057 : Int) * 1099511627776 < ((1684856054983 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2508256813682937133775155949560725229943087887770143768050741753629465871775697458100589395886919536430167044430721384710553424585028893543768782976824231999887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G033082P05AtanPositive.lo) = N3.frac (1684856054983) 1099511627776 := root129_rdn_cert (1684856054983 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1684856054985 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 440741001289326840468862398025646543891561046436698177511476226619128524403526989972685357912679737778747301397544479201711085026228750314626145887755691705878453218101428223 rfl
  have hInt17 : (4518948535610699970736504730673999098630788367230562261261676531885284284326824812576664255817496452436145460587385841132729575504744517959689742519380014708858622068242655999 : Int) * 1099511627776 ≤ (1684856054985 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2508256597364307370226020199846337532340411772843498891334020966898678412777444316521652668263727317398486512332974388770492741395959400287117524617513146694121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G033082P05AtanPositive.hi) = N3.frac (1684856054985) 1099511627776 := root129_rup_cert (1684856054985 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G033082P05AtanValue.lo = N3.frac (1684856054983) (1099511627776) := rfl
  have hBridge20 : q11EdgeS000G033082P05AtanValue.hi = N3.frac (1684856054985) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1684856054983 : Int) * 1099511627776 = (1684856054983 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G033082P05AtanPositive.lo) = q11EdgeS000G033082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1684856054985 : Int) * 1099511627776 = (1684856054985 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G033082P05AtanPositive.hi) = q11EdgeS000G033082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G033082P05 : EV := ⟨⟨((-433322191967 : Rat) / 549755813888), ((-866644383931 : Rat) / 1099511627776)⟩, ⟨((468192271691 : Rat) / 1099511627776), ((117048067923 : Rat) / 274877906944)⟩, ⟨((1684856054983 : Rat) / 1099511627776), ((1684856054985 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS000G033082P05AtU_exact : edge q11EdgeS000G033082P05U q11EdgeS000G033082Y = q11EdgeS000G033082P05 := by
  refine q11Edge082_exact q11EdgeS000G033082P05U q11EdgeS000G033082Y q11EdgeS000G033082P05LogArgument q11EdgeS000G033082P05AtanArgument q11EdgeS000G033082P05LogValue q11EdgeS000G033082P05AtanValue q11EdgeS000G033082P05
    q11EdgeS000G033082P05LogArgument_exact q11EdgeS000G033082P05AtanArgument_exact q11EdgeS000G033082P05LogValue_exact q11EdgeS000G033082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G033082P05U = N3.frac (956701796499617643493) (625412800917267222500) := rfl
  have hBridge5 : q11EdgeS000G033082Y = N3.frac (14713154965000000) (250165120366906889) := rfl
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
  have hInt17 : 0 < (625412800917267222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 625412800917267222499 rfl
  have hInt18 : (0 : Int) * 625412800917267222500 ≤ (956701796499617643493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 956701796499617643493 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G033082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250165120366906889 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250165120366906888 rfl
  have hInt22 : (0 : Int) * 250165120366906889 ≤ (14713154965000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14713154965000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G033082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G033082P05LogValue.lo = N3.frac (468192271691) (549755813888) := rfl
  have hBridge25 : q11EdgeS000G033082P05LogValue.hi = N3.frac (117048067923) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (468192271691 : Int) * (1099511627776 : Int) = (468192271691 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) = N3.frac (468192271691) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (117048067923 : Int) * (274877906944 : Int) = (117048067923 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) = N3.frac (117048067923) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G033082P05AtanValue.lo = N3.frac (1684856054983) (1099511627776) := rfl
  have hBridge37 : q11EdgeS000G033082P05AtanValue.hi = N3.frac (1684856054985) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((468192271691 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631319356085 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631319356085) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (137529729353698381943309074432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (956701796499617643493 : Int) * (-631319356085 : Int) * (137529729353698381943309074432000 : Int) = (-120796872426300263527741170040981 : Int) * 625412800917267222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) - (1 : Rat))) = N3.frac (-120796872426300263527741170040981) (137529729353698381943309074432000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (14713154965000000 : Int) * (1684856054983 : Int) * (4297804042303074435728408576 : Int) = (387336691104428741259296875 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.lo) = N3.frac (387336691104428741259296875) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (137529729353698381943309074432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (137529729353698381943309074432000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-120796872426300263527741170040981 : Int) * 4297804042303074435728408576 + (387336691104428741259296875 : Int) * 137529729353698381943309074432000) * (137529729353698381943309074432000 : Int) = (-108402098310958543807443670040981 : Int) * 137529729353698381943309074432000 * 4297804042303074435728408576 := rfl
  have hBridge57 : ((q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.lo)) = N3.frac (-108402098310958543807443670040981) (137529729353698381943309074432000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((117048067923 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157829839021 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157829839021) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (625412800917267222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (956701796499617643493 : Int) * (-157829839021 : Int) * (171912161692122977429136343040000 : Int) = (-150996090532636153960551558140353 : Int) * 625412800917267222500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) - (1 : Rat))) = N3.frac (-150996090532636153960551558140353) (171912161692122977429136343040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250165120366906889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (14713154965000000 : Int) * (1684856054985 : Int) * (4297804042303074435728408576 : Int) = (387336691104888527351953125 : Int) * 250165120366906889 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.hi) = N3.frac (387336691104888527351953125) (4297804042303074435728408576) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4297804042303074435728408576 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (171912161692122977429136343040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-150996090532636153960551558140353 : Int) * 4297804042303074435728408576 + (387336691104888527351953125 : Int) * 171912161692122977429136343040000) * (171912161692122977429136343040000 : Int) = (-135502622888440612866473433140353 : Int) * 171912161692122977429136343040000 * 4297804042303074435728408576 := rfl
  have hBridge77 : ((q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.hi)) = N3.frac (-135502622888440612866473433140353) (171912161692122977429136343040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (137529729353698381943309074432000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-866644383934 : Int) * 137529729353698381943309074432000 ≤ (-108402098310958543807443670040981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129681483134728172285927037599744 rfl
  have hInt80 : (-108402098310958543807443670040981 : Int) * 1099511627776 < ((-866644383934 : Int)+1) * 137529729353698381943309074432000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7848246218970209657382036832255 rfl
  have hBridge81 : (rdn ((q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.lo))) = N3.frac (-866644383934) 1099511627776 := root129_rdn_cert (-866644383934 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (171912161692122977429136343040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-866644383931 : Int)-1) * 171912161692122977429136343040000 < (-135502622888440612866473433140353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 101475324132153391923585532035071 rfl
  have hInt84 : (-135502622888440612866473433140353 : Int) * 1099511627776 ≤ (-866644383931 : Int) * 171912161692122977429136343040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70436837559969585505550811004928 rfl
  have hBridge85 : (rup ((q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.hi))) = N3.frac (-866644383931) 1099511627776 := root129_rup_cert (-866644383931 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G033082P05.g.lo = N3.frac (-433322191967) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-866644383934 : Int) * 549755813888 = (-433322191967 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.lo))) = q11EdgeS000G033082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G033082P05.g.hi = N3.frac (-866644383931) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-866644383931 : Int) * 1099511627776 = (-866644383931 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G033082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS000G033082Y * q11EdgeS000G033082P05AtanValue.hi))) = q11EdgeS000G033082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G033082P05.l.lo = N3.frac (468192271691) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (468192271691 : Int) * 1099511627776 = (468192271691 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.lo) = q11EdgeS000G033082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G033082P05.l.hi = N3.frac (117048067923) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (117048067923 : Int) * 274877906944 = (117048067923 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G033082P05LogValue.hi) = q11EdgeS000G033082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G033082P05.a.lo = N3.frac (1684856054983) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1684856054983 : Int) * 1099511627776 = (1684856054983 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS000G033082P05AtanValue.lo = q11EdgeS000G033082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G033082P05.a.hi = N3.frac (1684856054985) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1684856054985 : Int) * 1099511627776 = (1684856054985 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS000G033082P05AtanValue.hi = q11EdgeS000G033082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G033082P05_exact : edge (q11EdgeS000G033082X - pinnedEdge 5) q11EdgeS000G033082Y = q11EdgeS000G033082P05 := by
  rw [q11EdgeS000G033082P05U_exact]
  exact q11EdgeS000G033082P05AtU_exact

end Li2Lean.P0.Q11Data
end
