/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G037.Coordinates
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
def q11EdgeS001G037082P05U : Rat := ((59678480006325597293 : Rat) / 39200846170185722500)
def q11EdgeS001G037082P05LogArgument : Rat := ((3589860864579112944454613086113208927849 : Rat) / 1536706340458564627205650142847006250000)
def q11EdgeS001G037082P05AtanArgument : Rat := ((59678480006325597293 : Rat) / 5323522209375000000)
theorem q11EdgeS001G037082P05U_exact : q11EdgeS001G037082X - pinnedEdge 5 = q11EdgeS001G037082P05U := by
  have hBridge1 : q11EdgeS001G037082X = N3.frac (187958440810476208961) (78401692340371445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (78401692340371445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((187958440810476208961 : Int) * 32 - (28 : Int) * 78401692340371445000) * (39200846170185722500 : Int) = (59678480006325597293 : Int) * 78401692340371445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G037082X - pinnedEdge 5) = N3.frac (59678480006325597293) (39200846170185722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G037082P05U = N3.frac (59678480006325597293) (39200846170185722500) := rfl
  have hInt9 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (59678480006325597293 : Int) * 39200846170185722500 = (59678480006325597293 : Int) * 39200846170185722500 := rfl
  have hBridge12 : (q11EdgeS001G037082X - pinnedEdge 5) = q11EdgeS001G037082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G037082P05LogArgument_exact : q11EdgeS001G037082P05U ^ 2 + q11EdgeS001G037082Y ^ 2 = q11EdgeS001G037082P05LogArgument := by
  have hBridge1 : q11EdgeS001G037082P05U = N3.frac (59678480006325597293) (39200846170185722500) := rfl
  have hInt2 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (59678480006325597293 : Int) * (59678480006325597293 : Int) * (1536706340458564627205650142847006250000 : Int) = (3561520975865404063116722461113208927849 : Int) * 39200846170185722500 * 39200846170185722500 := rfl
  have hBridge6 : (q11EdgeS001G037082P05U * q11EdgeS001G037082P05U) = N3.frac (3561520975865404063116722461113208927849) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05U ^ 2) = (q11EdgeS001G037082P05U * q11EdgeS001G037082P05U) := pow_two q11EdgeS001G037082P05U
  have hBridge8 : (q11EdgeS001G037082P05U ^ 2) = N3.frac (3561520975865404063116722461113208927849) (1536706340458564627205650142847006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt10 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2129408883750000 : Int) * (2129408883750000 : Int) * (245873014473370340352904022855521 : Int) = (4534382194193421014062500000000 : Int) * 15680338468074289 * 15680338468074289 := rfl
  have hBridge14 : (q11EdgeS001G037082Y * q11EdgeS001G037082Y) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G037082Y ^ 2) = (q11EdgeS001G037082Y * q11EdgeS001G037082Y) := pow_two q11EdgeS001G037082Y
  have hBridge16 : (q11EdgeS001G037082Y ^ 2) = N3.frac (4534382194193421014062500000000) (245873014473370340352904022855521) := hBridge15.trans hBridge14
  have hInt17 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (245873014473370340352904022855521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((3561520975865404063116722461113208927849 : Int) * 245873014473370340352904022855521 + (4534382194193421014062500000000 : Int) * 1536706340458564627205650142847006250000) * (1536706340458564627205650142847006250000 : Int) = (3589860864579112944454613086113208927849 : Int) * 1536706340458564627205650142847006250000 * 245873014473370340352904022855521 := rfl
  have hBridge21 : ((q11EdgeS001G037082P05U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = N3.frac (3589860864579112944454613086113208927849) (1536706340458564627205650142847006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G037082P05LogArgument = N3.frac (3589860864579112944454613086113208927849) (1536706340458564627205650142847006250000) := rfl
  have hInt23 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3589860864579112944454613086113208927849 : Int) * 1536706340458564627205650142847006250000 = (3589860864579112944454613086113208927849 : Int) * 1536706340458564627205650142847006250000 := rfl
  have hBridge26 : ((q11EdgeS001G037082P05U ^ 2) + (q11EdgeS001G037082Y ^ 2)) = q11EdgeS001G037082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G037082P05AtanArgument_exact : q11EdgeS001G037082P05U / q11EdgeS001G037082Y = q11EdgeS001G037082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G037082P05U = N3.frac (59678480006325597293) (39200846170185722500) := rfl
  have hBridge2 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
  have hInt3 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (2129408883750000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (59678480006325597293 : Int) * 15680338468074289 * (5323522209375000000 : Int) = (59678480006325597293 : Int) * 39200846170185722500 * (2129408883750000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G037082P05U / q11EdgeS001G037082Y) = N3.frac (59678480006325597293) (5323522209375000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G037082P05AtanArgument = N3.frac (59678480006325597293) (5323522209375000000) := rfl
  have hInt10 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (59678480006325597293 : Int) * 5323522209375000000 = (59678480006325597293 : Int) * 5323522209375000000 := rfl
  have hBridge13 : (q11EdgeS001G037082P05U / q11EdgeS001G037082Y) = q11EdgeS001G037082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G037082P05LogK : Int := 1
def q11EdgeS001G037082P05LogDown : Rat := ((1284270669933 : Rat) / 1099511627776)
def q11EdgeS001G037082P05LogUp : Rat := ((642135334967 : Rat) / 549755813888)
def q11EdgeS001G037082P05LogY : Rat := ((184759042157 : Rat) / 2383782297709)
theorem q11EdgeS001G037082P05LogK_exact : logRed q11EdgeS001G037082P05LogArgument = q11EdgeS001G037082P05LogK := by
  have hBridge1 : q11EdgeS001G037082P05LogArgument = N3.frac (3589860864579112944454613086113208927849) (1536706340458564627205650142847006250000) := rfl
  have hInt2 : (1536706340458564627205650142847006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (198008969598003590648944187537217574649 : Int) * 3589860864579112944454613086113208927849 + (-462563752150194867713530788982464581026 : Int) * 1536706340458564627205650142847006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G037082P05LogArgument.num = (3589860864579112944454613086113208927849 : Int) ∧ q11EdgeS001G037082P05LogArgument.den = (1536706340458564627205650142847006250000 : Nat) := N3.canonical hInt2 (198008969598003590648944187537217574649) (-462563752150194867713530788982464581026) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 131 ≤ 3589860864579112944454613086113208927849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3589860864579112944454613086113208927849 : Nat) < 2 ^ (131 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3589860864579112944454613086113208927849 = 131 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 130 ≤ 1536706340458564627205650142847006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1536706340458564627205650142847006250000 : Nat) < 2 ^ (130 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1536706340458564627205650142847006250000 = 130 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3073412680917129254411300285694012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3589860864579112944454613086113208927849 : Int) * 1 * (3073412680917129254411300285694012500000 : Int) = (3589860864579112944454613086113208927849 : Int) * 1536706340458564627205650142847006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G037082P05LogArgument / pow2z (1 : Int)) = N3.frac (3589860864579112944454613086113208927849) (3073412680917129254411300285694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3073412680917129254411300285694012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073412680917129254411300285694012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3589860864579112944454613086113208927849 : Int) * 3 ≤ (4 : Int) * 3073412680917129254411300285694012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1524068129931178184281361884436423216453 rfl
  have hBridge42 : (q11EdgeS001G037082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3073412680917129254411300285694012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073412680917129254411300285694012499999 rfl
  have hInt45 : (2 : Int) * 3073412680917129254411300285694012500000 ≤ (3589860864579112944454613086113208927849 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4622757231903080324541238686951601783547 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G037082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (131 : Int) - 130 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G037082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G037082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3589860864579112944454613086113208927849 : Int) - (Nat.log2 1536706340458564627205650142847006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G037082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G037082P05LogDown_exact : rdn (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK) = q11EdgeS001G037082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogArgument = N3.frac (3589860864579112944454613086113208927849) (1536706340458564627205650142847006250000) := rfl
  have hInt10 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3073412680917129254411300285694012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3589860864579112944454613086113208927849 : Int) * 1 * (3073412680917129254411300285694012500000 : Int) = (3589860864579112944454613086113208927849 : Int) * 1536706340458564627205650142847006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK) = N3.frac (3589860864579112944454613086113208927849) (3073412680917129254411300285694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3073412680917129254411300285694012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1284270669933 : Int) * 3073412680917129254411300285694012500000 ≤ (3589860864579112944454613086113208927849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 720022269490493430721480052153565833824 rfl
  have hInt18 : (3589860864579112944454613086113208927849 : Int) * 1099511627776 < ((1284270669933 : Int)+1) * 3073412680917129254411300285694012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2353390411426635823689820233540446666175 rfl
  have hBridge19 : (rdn (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK)) = N3.frac (1284270669933) 1099511627776 := root129_rdn_cert (1284270669933 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P05LogDown = N3.frac (1284270669933) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284270669933 : Int) * 1099511627776 = (1284270669933 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK)) = q11EdgeS001G037082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P05LogUp_exact : rup (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK) = q11EdgeS001G037082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G037082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G037082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G037082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogArgument = N3.frac (3589860864579112944454613086113208927849) (1536706340458564627205650142847006250000) := rfl
  have hInt10 : (1536706340458564627205650142847006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3073412680917129254411300285694012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3589860864579112944454613086113208927849 : Int) * 1 * (3073412680917129254411300285694012500000 : Int) = (3589860864579112944454613086113208927849 : Int) * 1536706340458564627205650142847006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK) = N3.frac (3589860864579112944454613086113208927849) (3073412680917129254411300285694012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3073412680917129254411300285694012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1284270669934 : Int)-1) * 3073412680917129254411300285694012500000 < (3589860864579112944454613086113208927849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 720022269490493430721480052153565833823 rfl
  have hInt18 : (3589860864579112944454613086113208927849 : Int) * 1099511627776 ≤ (1284270669934 : Int) * 3073412680917129254411300285694012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2353390411426635823689820233540446666176 rfl
  have hBridge19 : (rup (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK)) = N3.frac (1284270669934) 1099511627776 := root129_rup_cert (1284270669934 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G037082P05LogUp = N3.frac (642135334967) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1284270669934 : Int) * 549755813888 = (642135334967 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G037082P05LogArgument / pow2z q11EdgeS001G037082P05LogK)) = q11EdgeS001G037082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G037082P05LogY_exact : logCoordinate q11EdgeS001G037082P05LogDown = q11EdgeS001G037082P05LogY := by
  have hBridge1 : q11EdgeS001G037082P05LogDown = N3.frac (1284270669933) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1284270669933 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (184759042157 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G037082P05LogDown - (1 : Rat)) = N3.frac (184759042157) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1284270669933 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2383782297709 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G037082P05LogDown + (1 : Rat)) = N3.frac (2383782297709) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (184759042157 : Int) * 1099511627776 * (2383782297709 : Int) = (184759042157 : Int) * 1099511627776 * (2383782297709 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G037082P05LogDown - (1 : Rat)) / (q11EdgeS001G037082P05LogDown + (1 : Rat))) = N3.frac (184759042157) (2383782297709) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G037082P05LogDown = ((q11EdgeS001G037082P05LogDown - (1 : Rat)) / (q11EdgeS001G037082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G037082P05LogDown = N3.frac (184759042157) (2383782297709) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt23 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (184759042157 : Int) * 2383782297709 = (184759042157 : Int) * 2383782297709 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G037082P05LogDown = q11EdgeS001G037082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G037082P05LogH0 : Rat := ((20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748 : Rat) / 20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465)
def q11EdgeS001G037082P05LogH1 : Rat := ((1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267 : Rat) / 3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265)
def q11EdgeS001G037082P05LogH2 : Rat := ((127702977713266269030005056920771071544032918788558357549905915740962675182688 : Rat) / 635774025503206203181869706053992578772638936246534594614128036930662416160065)
def q11EdgeS001G037082P05LogH3 : Rat := ((3211707052519532553014137064345507937082739335739615 : Rat) / 22376883246062919941955093327765259626010903614554373)
def q11EdgeS001G037082P05LogH4 : Rat := ((62813821604507743502049332 : Rat) / 562559386244209151158219419)
def q11EdgeS001G037082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P05LogP1 : Rat := ((34135903658772103212649 : Rat) / 5682418042870799506648681)
def q11EdgeS001G037082P05LogP2 : Rat := ((1165259918600970662726633245311066906913597201 : Rat) / 32289874813943607419848619520584790225123959039761)
def q11EdgeS001G037082P05LogP3 : Rat := ((39777200318791357614843685734819492342354851857736237085953234195449 : Rat) / 183484567244792555030842628009810268044051641052390936396573748031937205241)
def q11EdgeS001G037082P05LogP4 : Rat := ((1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401 : Rat) / 1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121)
def q11EdgeS001G037082P05LogP5 : Rat := ((46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249 : Rat) / 5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401)
def q11EdgeS001G037082P05LogP6 : Rat := ((1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601 : Rat) / 33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081)
theorem q11EdgeS001G037082P05LogH6_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 6 0 = q11EdgeS001G037082P05LogH6 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G037082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G037082P05LogH5_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 5 1 = q11EdgeS001G037082P05LogH5 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34135903658772103212649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5682418042870799506648681 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH6)) = q11EdgeS001G037082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 5 0 q11EdgeS001G037082P05LogH6 q11EdgeS001G037082P05LogH5 q11EdgeS001G037082P05LogH6_exact hBridge32
theorem q11EdgeS001G037082P05LogH4_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 4 2 = q11EdgeS001G037082P05LogH4 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH4 = N3.frac (62813821604507743502049332) (562559386244209151158219419) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62506598471578794573135491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34135903658772103212649 : Int) * (1 : Int) * (62506598471578794573135491 : Int) = (34135903658772103212649 : Int) * 5682418042870799506648681 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH5) = N3.frac (34135903658772103212649) (62506598471578794573135491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62506598471578794573135491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (562559386244209151158219419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62506598471578794573135491 + (34135903658772103212649 : Int) * 9) * (562559386244209151158219419 : Int) = (62813821604507743502049332 : Int) * 9 * 62506598471578794573135491 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH5)) = N3.frac (62813821604507743502049332) (562559386244209151158219419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (562559386244209151158219419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (562559386244209151158219419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62813821604507743502049332 : Int) * 562559386244209151158219419 = (62813821604507743502049332 : Int) * 562559386244209151158219419 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH5)) = q11EdgeS001G037082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 4 1 q11EdgeS001G037082P05LogH5 q11EdgeS001G037082P05LogH4 q11EdgeS001G037082P05LogH5_exact hBridge32
theorem q11EdgeS001G037082P05LogH3_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 3 3 = q11EdgeS001G037082P05LogH3 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH3 = N3.frac (3211707052519532553014137064345507937082739335739615) (22376883246062919941955093327765259626010903614554373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P05LogH4 = N3.frac (62813821604507743502049332) (562559386244209151158219419) := rfl
  have hInt19 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (562559386244209151158219419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3196697606580417134565013332537894232287271944936339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34135903658772103212649 : Int) * (62813821604507743502049332 : Int) * (3196697606580417134565013332537894232287271944936339 : Int) = (2144206562730774064160533115373386399352484400468 : Int) * 5682418042870799506648681 * 562559386244209151158219419 := rfl
  have hBridge23 : ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH4) = N3.frac (2144206562730774064160533115373386399352484400468) (3196697606580417134565013332537894232287271944936339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3196697606580417134565013332537894232287271944936339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (22376883246062919941955093327765259626010903614554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3196697606580417134565013332537894232287271944936339 + (2144206562730774064160533115373386399352484400468 : Int) * 7) * (22376883246062919941955093327765259626010903614554373 : Int) = (3211707052519532553014137064345507937082739335739615 : Int) * 7 * 3196697606580417134565013332537894232287271944936339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH4)) = N3.frac (3211707052519532553014137064345507937082739335739615) (22376883246062919941955093327765259626010903614554373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (22376883246062919941955093327765259626010903614554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (22376883246062919941955093327765259626010903614554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3211707052519532553014137064345507937082739335739615 : Int) * 22376883246062919941955093327765259626010903614554373 = (3211707052519532553014137064345507937082739335739615 : Int) * 22376883246062919941955093327765259626010903614554373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH4)) = q11EdgeS001G037082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 3 2 q11EdgeS001G037082P05LogH4 q11EdgeS001G037082P05LogH3 q11EdgeS001G037082P05LogH4_exact hBridge32
theorem q11EdgeS001G037082P05LogH2_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 2 4 = q11EdgeS001G037082P05LogH2 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH2 = N3.frac (127702977713266269030005056920771071544032918788558357549905915740962675182688) (635774025503206203181869706053992578772638936246534594614128036930662416160065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P05LogH3 = N3.frac (3211707052519532553014137064345507937082739335739615) (22376883246062919941955093327765259626010903614554373) := rfl
  have hInt19 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (22376883246062919941955093327765259626010903614554373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (127154805100641240636373941210798515754527787249306918922825607386132483232013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34135903658772103212649 : Int) * (3211707052519532553014137064345507937082739335739615 : Int) * (127154805100641240636373941210798515754527787249306918922825607386132483232013 : Int) = (109634522525005678726223141994511157901026307850287725416061670966038390135 : Int) * 5682418042870799506648681 * 22376883246062919941955093327765259626010903614554373 := rfl
  have hBridge23 : ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH3) = N3.frac (109634522525005678726223141994511157901026307850287725416061670966038390135) (127154805100641240636373941210798515754527787249306918922825607386132483232013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (127154805100641240636373941210798515754527787249306918922825607386132483232013 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (635774025503206203181869706053992578772638936246534594614128036930662416160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 127154805100641240636373941210798515754527787249306918922825607386132483232013 + (109634522525005678726223141994511157901026307850287725416061670966038390135 : Int) * 5) * (635774025503206203181869706053992578772638936246534594614128036930662416160065 : Int) = (127702977713266269030005056920771071544032918788558357549905915740962675182688 : Int) * 5 * 127154805100641240636373941210798515754527787249306918922825607386132483232013 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH3)) = N3.frac (127702977713266269030005056920771071544032918788558357549905915740962675182688) (635774025503206203181869706053992578772638936246534594614128036930662416160065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (635774025503206203181869706053992578772638936246534594614128036930662416160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (635774025503206203181869706053992578772638936246534594614128036930662416160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (127702977713266269030005056920771071544032918788558357549905915740962675182688 : Int) * 635774025503206203181869706053992578772638936246534594614128036930662416160065 = (127702977713266269030005056920771071544032918788558357549905915740962675182688 : Int) * 635774025503206203181869706053992578772638936246534594614128036930662416160065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH3)) = q11EdgeS001G037082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 2 3 q11EdgeS001G037082P05LogH3 q11EdgeS001G037082P05LogH2 q11EdgeS001G037082P05LogH3_exact hBridge32
theorem q11EdgeS001G037082P05LogH1_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 1 5 = q11EdgeS001G037082P05LogH1 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH1 = N3.frac (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267) (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P05LogH2 = N3.frac (127702977713266269030005056920771071544032918788558357549905915740962675182688) (635774025503206203181869706053992578772638936246534594614128036930662416160065) := rfl
  have hInt19 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (635774025503206203181869706053992578772638936246534594614128036930662416160065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34135903658772103212649 : Int) * (127702977713266269030005056920771071544032918788558357549905915740962675182688 : Int) * (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) = (4359256544158378387466618268165480274725776476344176207496763687705268746101472698269254867787420512 : Int) * 5682418042870799506648681 * 635774025503206203181869706053992578772638936246534594614128036930662416160065 := rfl
  have hBridge23 : ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH2) = N3.frac (4359256544158378387466618268165480274725776476344176207496763687705268746101472698269254867787420512) (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 + (4359256544158378387466618268165480274725776476344176207496763687705268746101472698269254867787420512 : Int) * 3) * (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) = (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267 : Int) * 3 * 3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH2)) = N3.frac (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267) (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267 : Int) * 3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 = (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267 : Int) * 3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH2)) = q11EdgeS001G037082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 1 4 q11EdgeS001G037082P05LogH2 q11EdgeS001G037082P05LogH1 q11EdgeS001G037082P05LogH2_exact hBridge32
theorem q11EdgeS001G037082P05LogH0_exact : hsum (q11EdgeS001G037082P05LogY ^ 2) 0 6 = q11EdgeS001G037082P05LogH0 := by
  have hBridge1 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt2 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge6 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge8 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G037082P05LogH0 = N3.frac (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748) (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G037082P05LogH1 = N3.frac (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267) (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265) := rfl
  have hInt19 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34135903658772103212649 : Int) * (1208603854446831300239203991187764522616775802141239500341876497740395161795475970452235936769459795267 : Int) * (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) = (41256784737017655067182702629467430016211156909771940109469769181265486315634237721216643772107911692123746321079892504732283 : Int) * 5682418042870799506648681 * 3612733793708018765555212118758797127026150076994685972403139202158069679148123493261900045705017124265 := rfl
  have hBridge23 : ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH1) = N3.frac (41256784737017655067182702629467430016211156909771940109469769181265486315634237721216643772107911692123746321079892504732283) (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 + (41256784737017655067182702629467430016211156909771940109469769181265486315634237721216643772107911692123746321079892504732283 : Int) * 1) * (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) = (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748 : Int) * 1 * 20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH1)) = N3.frac (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748) (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748 : Int) * 20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 = (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748 : Int) * 20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G037082P05LogY ^ 2) * q11EdgeS001G037082P05LogH1)) = q11EdgeS001G037082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 0 5 q11EdgeS001G037082P05LogH1 q11EdgeS001G037082P05LogH0 q11EdgeS001G037082P05LogH1_exact hBridge32
theorem q11EdgeS001G037082P05LogP0_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P05LogP0 := by
  have hBridge1 : q11EdgeS001G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G037082P05LogP1_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P05LogP1 := by
  have hBridge1 : q11EdgeS001G037082P05LogP1 = N3.frac (34135903658772103212649) (5682418042870799506648681) := rfl
  have hBridge2 : q11EdgeS001G037082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt4 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge8 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge10 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34135903658772103212649 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 1 * 5682418042870799506648681 := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogP0 * (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34135903658772103212649 : Int) * 5682418042870799506648681 = (34135903658772103212649 : Int) * 5682418042870799506648681 := rfl
  have hBridge19 : (q11EdgeS001G037082P05LogP0 * (q11EdgeS001G037082P05LogY ^ 2)) = q11EdgeS001G037082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 0 q11EdgeS001G037082P05LogP0 q11EdgeS001G037082P05LogP1 q11EdgeS001G037082P05LogP0_exact hBridge19
theorem q11EdgeS001G037082P05LogP2_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P05LogP2 := by
  have hBridge1 : q11EdgeS001G037082P05LogP2 = N3.frac (1165259918600970662726633245311066906913597201) (32289874813943607419848619520584790225123959039761) := rfl
  have hBridge2 : q11EdgeS001G037082P05LogP1 = N3.frac (34135903658772103212649) (5682418042870799506648681) := rfl
  have hBridge3 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt4 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge8 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge10 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge9.trans hBridge8
  have hInt11 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32289874813943607419848619520584790225123959039761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34135903658772103212649 : Int) * (34135903658772103212649 : Int) * (32289874813943607419848619520584790225123959039761 : Int) = (1165259918600970662726633245311066906913597201 : Int) * 5682418042870799506648681 * 5682418042870799506648681 := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogP1 * (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (1165259918600970662726633245311066906913597201) (32289874813943607419848619520584790225123959039761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32289874813943607419848619520584790225123959039761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32289874813943607419848619520584790225123959039761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1165259918600970662726633245311066906913597201 : Int) * 32289874813943607419848619520584790225123959039761 = (1165259918600970662726633245311066906913597201 : Int) * 32289874813943607419848619520584790225123959039761 := rfl
  have hBridge19 : (q11EdgeS001G037082P05LogP1 * (q11EdgeS001G037082P05LogY ^ 2)) = q11EdgeS001G037082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 1 q11EdgeS001G037082P05LogP1 q11EdgeS001G037082P05LogP2 q11EdgeS001G037082P05LogP1_exact hBridge19
theorem q11EdgeS001G037082P05LogP3_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P05LogP3 := by
  have hBridge1 : q11EdgeS001G037082P05LogP3 = N3.frac (39777200318791357614843685734819492342354851857736237085953234195449) (183484567244792555030842628009810268044051641052390936396573748031937205241) := rfl
  have hBridge2 : q11EdgeS001G037082P05LogP2 = N3.frac (1165259918600970662726633245311066906913597201) (32289874813943607419848619520584790225123959039761) := rfl
  have hBridge3 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt4 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge8 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge10 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge9.trans hBridge8
  have hInt11 : (32289874813943607419848619520584790225123959039761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (183484567244792555030842628009810268044051641052390936396573748031937205241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1165259918600970662726633245311066906913597201 : Int) * (34135903658772103212649 : Int) * (183484567244792555030842628009810268044051641052390936396573748031937205241 : Int) = (39777200318791357614843685734819492342354851857736237085953234195449 : Int) * 32289874813943607419848619520584790225123959039761 * 5682418042870799506648681 := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogP2 * (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (39777200318791357614843685734819492342354851857736237085953234195449) (183484567244792555030842628009810268044051641052390936396573748031937205241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (183484567244792555030842628009810268044051641052390936396573748031937205241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (183484567244792555030842628009810268044051641052390936396573748031937205241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39777200318791357614843685734819492342354851857736237085953234195449 : Int) * 183484567244792555030842628009810268044051641052390936396573748031937205241 = (39777200318791357614843685734819492342354851857736237085953234195449 : Int) * 183484567244792555030842628009810268044051641052390936396573748031937205241 := rfl
  have hBridge19 : (q11EdgeS001G037082P05LogP2 * (q11EdgeS001G037082P05LogY ^ 2)) = q11EdgeS001G037082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 2 q11EdgeS001G037082P05LogP2 q11EdgeS001G037082P05LogP3 q11EdgeS001G037082P05LogP2_exact hBridge19
theorem q11EdgeS001G037082P05LogP4_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P05LogP4 := by
  have hBridge1 : q11EdgeS001G037082P05LogP4 = N3.frac (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401) (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121) := rfl
  have hBridge2 : q11EdgeS001G037082P05LogP3 = N3.frac (39777200318791357614843685734819492342354851857736237085953234195449) (183484567244792555030842628009810268044051641052390936396573748031937205241) := rfl
  have hBridge3 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt4 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge8 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge10 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge9.trans hBridge8
  have hInt11 : (183484567244792555030842628009810268044051641052390936396573748031937205241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39777200318791357614843685734819492342354851857736237085953234195449 : Int) * (34135903658772103212649 : Int) * (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 : Int) = (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401 : Int) * 183484567244792555030842628009810268044051641052390936396573748031937205241 * 5682418042870799506648681 := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogP3 * (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401) (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401 : Int) * 1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 = (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401 : Int) * 1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 := rfl
  have hBridge19 : (q11EdgeS001G037082P05LogP3 * (q11EdgeS001G037082P05LogY ^ 2)) = q11EdgeS001G037082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 3 q11EdgeS001G037082P05LogP3 q11EdgeS001G037082P05LogP4 q11EdgeS001G037082P05LogP3_exact hBridge19
theorem q11EdgeS001G037082P05LogP5_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P05LogP5 := by
  have hBridge1 : q11EdgeS001G037082P05LogP5 = N3.frac (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249) (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401) := rfl
  have hBridge2 : q11EdgeS001G037082P05LogP4 = N3.frac (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401) (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121) := rfl
  have hBridge3 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt4 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge8 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge10 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge9.trans hBridge8
  have hInt11 : (1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1357830677897940774699650361152584186344900238184185946434876882147887036125320057675034401 : Int) * (34135903658772103212649 : Int) * (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 : Int) = (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249 : Int) * 1042636015500149715888950106423895274755021667242333613969159942902761812163960604115988469178937121 * 5682418042870799506648681 := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogP4 * (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249) (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249 : Int) * 5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 = (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249 : Int) * 5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 := rfl
  have hBridge19 : (q11EdgeS001G037082P05LogP4 * (q11EdgeS001G037082P05LogY ^ 2)) = q11EdgeS001G037082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 4 q11EdgeS001G037082P05LogP4 q11EdgeS001G037082P05LogP5 q11EdgeS001G037082P05LogP4_exact hBridge19
theorem q11EdgeS001G037082P05LogP6_exact : (q11EdgeS001G037082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P05LogP6 := by
  have hBridge1 : q11EdgeS001G037082P05LogP6 = N3.frac (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601) (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081) := rfl
  have hBridge2 : q11EdgeS001G037082P05LogP5 = N3.frac (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249) (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401) := rfl
  have hBridge3 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hInt4 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge8 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge10 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge9.trans hBridge8
  have hInt11 : (5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (46350777205649321670375518204876651564706777047041955477317921091520857042208255239329476121875990888653693338249 : Int) * (34135903658772103212649 : Int) * (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 : Int) = (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601 : Int) * 5924693706624969327180221041873753330571617727876322863778700394594306961626946631996060458070347677055215268747324336587401 * 5682418042870799506648681 := rfl
  have hBridge15 : (q11EdgeS001G037082P05LogP5 * (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601) (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601 : Int) * 33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 = (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601 : Int) * 33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 := rfl
  have hBridge19 : (q11EdgeS001G037082P05LogP5 * (q11EdgeS001G037082P05LogY ^ 2)) = q11EdgeS001G037082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05LogY ^ 2) 5 q11EdgeS001G037082P05LogP5 q11EdgeS001G037082P05LogP6 q11EdgeS001G037082P05LogP5_exact hBridge19
def q11EdgeS001G037082P05LogPositive : QI := ⟨((932904895011 : Rat) / 1099511627776), ((932904895013 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P05LogPositive_exact : logPos q11EdgeS001G037082P05LogArgument q11EdgeS001G037082P05LogK = q11EdgeS001G037082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G037082P05LogArgument q11EdgeS001G037082P05LogK q11EdgeS001G037082P05LogDown q11EdgeS001G037082P05LogUp q11EdgeS001G037082P05LogY q11EdgeS001G037082P05LogH0 q11EdgeS001G037082P05LogP6 q11EdgeS001G037082P05LogPositive
    q11EdgeS001G037082P05LogDown_exact q11EdgeS001G037082P05LogUp_exact q11EdgeS001G037082P05LogY_exact q11EdgeS001G037082P05LogH0_exact q11EdgeS001G037082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05LogDown = N3.frac (1284270669933) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G037082P05LogUp = N3.frac (642135334967) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G037082P05LogY = N3.frac (184759042157) (2383782297709) := rfl
  have hBridge7 : q11EdgeS001G037082P05LogH0 = N3.frac (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748) (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465) := rfl
  have hBridge8 : q11EdgeS001G037082P05LogP6 = N3.frac (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601) (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1284270669933 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1284270669932 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G037082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2383782297709 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2383782297708 rfl
  have hInt15 : (0 : Int) * 2383782297709 ≤ (184759042157 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 184759042157 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G037082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (184759042157 : Int) * (20570320478192536373746648612722022720446866584001230663102666636450539108353004317587566130985862612688444652530558718780076748 : Int) * (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) = (3800552708413375227039812959075373762329354449072037957824066649503082547965569915550764147333842374428714508663654715053852107495427465436 : Int) * 2383782297709 * 20529063693455518718679465910092555290430655427091458722993196867269273622037370079866349487213754700996320906209478826275344465 := rfl
  have hBridge21 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0) = N3.frac (3800552708413375227039812959075373762329354449072037957824066649503082547965569915550764147333842374428714508663654715053852107495427465436) (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3800552708413375227039812959075373762329354449072037957824066649503082547965569915550764147333842374428714508663654715053852107495427465436 : Int) * (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) = (7601105416826750454079625918150747524658708898144075915648133299006165095931139831101528294667684748857429017327309430107704214990854930872 : Int) * 1 * 48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) = N3.frac (7601105416826750454079625918150747524658708898144075915648133299006165095931139831101528294667684748857429017327309430107704214990854930872) (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80253812725155849261003392645978283641355040924133717221907708616324196673796501782885638820106615748429566210461109762683785613146957555862455274955431490526429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (184759042157 : Int) * (1582225665201255281862250202337279036202688942349389801319333625843330565815116970897703579079565566088670867154254039483703302332311601 : Int) * (80253812725155849261003392645978283641355040924133717221907708616324196673796501782885638820106615748429566210461109762683785613146957555862455274955431490526429 : Int) = (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * 2383782297709 * 33666586417008800989239057489572333996256813430302790985037267355766747737768721938288484137467390754334973637753134741698609519157211614605757868081 := rfl
  have hBridge31 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) = N3.frac (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357) (80253812725155849261003392645978283641355040924133717221907708616324196673796501782885638820106615748429566210461109762683785613146957555862455274955431490526429) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2383782297709 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (184759042157 : Int) * (184759042157 : Int) * (5682418042870799506648681 : Int) = (34135903658772103212649 : Int) * 2383782297709 * 2383782297709 := rfl
  have hBridge36 : (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) = N3.frac (34135903658772103212649) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G037082P05LogY ^ 2) = (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogY) := pow_two q11EdgeS001G037082P05LogY
  have hBridge38 : (q11EdgeS001G037082P05LogY ^ 2) = N3.frac (34135903658772103212649) (5682418042870799506648681) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5682418042870799506648681 - (34135903658772103212649 : Int) * 1) * (5682418042870799506648681 : Int) = (5648282139212027403436032 : Int) * 1 * 5682418042870799506648681 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2)) = N3.frac (5648282139212027403436032) (5682418042870799506648681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80253812725155849261003392645978283641355040924133717221907708616324196673796501782885638820106615748429566210461109762683785613146957555862455274955431490526429 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5682418042870799506648681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (79771705214098633075418685718827248469818189636258393205219564487056621047841540317571024722935608026605095853075676596001848360582045651846995723747739343781888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5648282139212027403436032 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * 5682418042870799506648681 * (79771705214098633075418685718827248469818189636258393205219564487056621047841540317571024722935608026605095853075676596001848360582045651846995723747739343781888 : Int) = (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * 80253812725155849261003392645978283641355040924133717221907708616324196673796501782885638820106615748429566210461109762683785613146957555862455274955431490526429 * (5648282139212027403436032 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))) = N3.frac (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357) (79771705214098633075418685718827248469818189636258393205219564487056621047841540317571024722935608026605095853075676596001848360582045651846995723747739343781888) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (79771705214098633075418685718827248469818189636258393205219564487056621047841540317571024722935608026605095853075676596001848360582045651846995723747739343781888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * (39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 : Int) = (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * 1 * 79771705214098633075418685718827248469818189636258393205219564487056621047841540317571024722935608026605095853075676596001848360582045651846995723747739343781888 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2)))) = N3.frac (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357) (39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G037082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G037082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G037082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G037082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((642135334967 : Int) * 1099511627776 - (1284270669933 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G037082P05LogUp - q11EdgeS001G037082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1284270669933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1284270669933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1284270669933 : Int) = (1 : Int) * 1099511627776 * (1284270669933 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G037082P05LogUp - q11EdgeS001G037082P05LogDown) / q11EdgeS001G037082P05LogDown) = N3.frac (1) (1284270669933) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((7601105416826750454079625918150747524658708898144075915648133299006165095931139831101528294667684748857429017327309430107704214990854930872 : Int) * 39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 - (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * 48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685) * (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) = (7155531327354716906934609871314769677381411163154877525548483122601362617947497100214596934035946982913585677276085563101246674018859845873133376031687679638652649 : Int) * 48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 * 39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) = N3.frac (7155531327354716906934609871314769677381411163154877525548483122601362617947497100214596934035946982913585677276085563101246674018859845873133376031687679638652649) (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G037082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((7155531327354716906934609871314769677381411163154877525548483122601362617947497100214596934035946982913585677276085563101246674018859845873133376031687679638652649 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320) * (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 : Int) = (3727678907334841771025745453710695267250873931260209019976713129597675765276230768565415627120446166361685314218224775941383366620975021333696924862337558287979703254775149910169 : Int) * 46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogK : Rat) * L2.lo)) = N3.frac (3727678907334841771025745453710695267250873931260209019976713129597675765276230768565415627120446166361685314218224775941383366620975021333696924862337558287979703254775149910169) (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((7601105416826750454079625918150747524658708898144075915648133299006165095931139831101528294667684748857429017327309430107704214990854930872 : Int) * 39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 + (292330498378806092510906402600515117382444935496288652925184615596335576686721859493974957701651237682222310344650568702857080950095675512419163357 : Int) * 48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685) * (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) = (7155531327355392190385864913388469871171418353076030973349479549389619794409524635396743261531378065065876491635131496638142816832563445730128097042121367906007319 : Int) * 48936818620999806437200196825437368263077911614122928201585253778234529771155666866847375420260418097570110121359544522174025071073155330685 * 39885852607049316537709342859413624234909094818129196602609782243528310523920770158785512361467804013302547926537838298000924180291022825923497861873869671890944 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) = N3.frac (7155531327355392190385864913388469871171418353076030973349479549389619794409524635396743261531378065065876491635131496638142816832563445730128097042121367906007319) (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1284270669933 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((7155531327355392190385864913388469871171418353076030973349479549389619794409524635396743261531378065065876491635131496638142816832563445730128097042121367906007319 : Int) * 1284270669933 + (1 : Int) * 46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320) * (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) = (7155531327391263257785967823250034478859101172077413877615316186974612180173087770028858794897680830130999094563319257284689220635049783351622416448000005180078359 : Int) * 46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 * 1284270669933 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogUp - q11EdgeS001G037082P05LogDown) / q11EdgeS001G037082P05LogDown)) = N3.frac (7155531327391263257785967823250034478859101172077413877615316186974612180173087770028858794897680830130999094563319257284689220635049783351622416448000005180078359) (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G037082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((7155531327391263257785967823250034478859101172077413877615316186974612180173087770028858794897680830130999094563319257284689220635049783351622416448000005180078359 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320) * (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 : Int) = (3727678907338327102646670032539164234886862576806660501610677007169562665634583903512766802382598107351256950805818713607208923325624101678152654141335786065972652743459262408551 : Int) * 46068159761141960601054291002622735991320004514939222076014298491275198655128489533397266777495313635364442855151203234191067428236131363941640030464319471034040320 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogUp - q11EdgeS001G037082P05LogDown) / q11EdgeS001G037082P05LogDown)) + ((q11EdgeS001G037082P05LogK : Rat) * L2.hi)) = N3.frac (3727678907338327102646670032539164234886862576806660501610677007169562665634583903512766802382598107351256950805818713607208923325624101678152654141335786065972652743459262408551) (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (932904895011 : Int) * 4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 ≤ (3727678907334841771025745453710695267250873931260209019976713129597675765276230768565415627120446166361685314218224775941383366620975021333696924862337558287979703254775149910169 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3701705426057662036394758770224512100482351323504066199589463458430667347891235032581260985867075366817202294357391155508974202764493928149792327515167334155270322604337365254144 rfl
  have hInt114 : (3727678907334841771025745453710695267250873931260209019976713129597675765276230768565415627120446166361685314218224775941383366620975021333696924862337558287979703254775149910169 : Int) * 1099511627776 < ((932904895011 : Int)+1) * 4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 691696650772435219412573364272437666756266050433466423321446050396084232836198127570913656456925338459710667140030417575958832917815352621619571142089695476729677395662634745855 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogK : Rat) * L2.lo))) = N3.frac (932904895011) 1099511627776 := root129_rdn_cert (932904895011 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((932904895013 : Int)-1) * 4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 < (3727678907338327102646670032539164234886862576806660501610677007169562665634583903512766802382598107351256950805818713607208923325624101678152654141335786065972652743459262408551 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3140465993089513030404568331075700637076095541533124812928698218387888891758484644424430505624881046926017743121305361614141963476110323698904703658157747077685747970236351512575 rfl
  have hInt118 : (3727678907338327102646670032539164234886862576806660501610677007169562665634583903512766802382598107351256950805818713607208923325624101678152654141335786065972652743459262408551 : Int) * 1099511627776 ≤ (932904895013 : Int) * 4393402076830097255807332134496949767238617373937532622910909508826751580727433160152174642324000705276912961497421573084933035682309280771411898657257029632000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1252936083740584225402763803421249130162521832404407809982211290438862688968948515727744136699119658350895218376116211470791072206198957072507194999099282554314252029763648487424 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogUp - q11EdgeS001G037082P05LogDown) / q11EdgeS001G037082P05LogDown)) + ((q11EdgeS001G037082P05LogK : Rat) * L2.hi))) = N3.frac (932904895013) 1099511627776 := root129_rup_cert (932904895013 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G037082P05LogPositive.lo = N3.frac (932904895011) (1099511627776) := rfl
  have hBridge121 : q11EdgeS001G037082P05LogPositive.hi = N3.frac (932904895013) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (932904895011 : Int) * 1099511627776 = (932904895011 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogK : Rat) * L2.lo))) = q11EdgeS001G037082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (932904895013 : Int) * 1099511627776 = (932904895013 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G037082P05LogY * q11EdgeS001G037082P05LogP6) / ((1 : Rat) - (q11EdgeS001G037082P05LogY ^ 2))))) + ((q11EdgeS001G037082P05LogUp - q11EdgeS001G037082P05LogDown) / q11EdgeS001G037082P05LogDown)) + ((q11EdgeS001G037082P05LogK : Rat) * L2.hi))) = q11EdgeS001G037082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G037082P05LogValue : QI := ⟨((932904895011 : Rat) / 1099511627776), ((932904895013 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G037082P05LogValue_exact : logI q11EdgeS001G037082P05LogArgument = q11EdgeS001G037082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G037082P05LogArgument q11EdgeS001G037082P05LogK q11EdgeS001G037082P05LogPositive q11EdgeS001G037082P05LogValue q11EdgeS001G037082P05LogK_exact q11EdgeS001G037082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05LogArgument = N3.frac (3589860864579112944454613086113208927849) (1536706340458564627205650142847006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1536706340458564627205650142847006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1536706340458564627205650142847006249999 rfl
  have hInt7 : (0 : Int) * 1536706340458564627205650142847006250000 < (3589860864579112944454613086113208927849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3589860864579112944454613086113208927848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G037082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P05LogPositive.lo = N3.frac (932904895011) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G037082P05LogPositive.hi = N3.frac (932904895013) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G037082P05LogValue.lo = N3.frac (932904895011) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G037082P05LogValue.hi = N3.frac (932904895013) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (932904895011 : Int) * 1099511627776 = (932904895011 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G037082P05LogPositive.lo = q11EdgeS001G037082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (932904895013 : Int) * 1099511627776 = (932904895013 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G037082P05LogPositive.hi = q11EdgeS001G037082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G037082P05AtanMagnitude : Rat := ((59678480006325597293 : Rat) / 5323522209375000000)
def q11EdgeS001G037082P05AtanReduced : Rat := ((5323522209375000000 : Rat) / 59678480006325597293)
def q11EdgeS001G037082P05AtanRatio : Rat := ((5323522209375000000 : Rat) / 59678480006325597293)
def q11EdgeS001G037082P05AtanDown : Rat := ((24520038753 : Rat) / 274877906944)
def q11EdgeS001G037082P05AtanUp : Rat := ((98080155013 : Rat) / 1099511627776)
def q11EdgeS001G037082P05AtanIndex : Nat := 0
theorem q11EdgeS001G037082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G037082P05AtanArgument = q11EdgeS001G037082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G037082P05AtanArgument = N3.frac (59678480006325597293) (5323522209375000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt5 : (0 : Int) * 5323522209375000000 ≤ (59678480006325597293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59678480006325597293 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G037082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G037082P05AtanMagnitude = N3.frac (59678480006325597293) (5323522209375000000) := rfl
  have hInt8 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59678480006325597293 : Int) * 5323522209375000000 = (59678480006325597293 : Int) * 5323522209375000000 := rfl
  have hBridge11 : q11EdgeS001G037082P05AtanArgument = q11EdgeS001G037082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G037082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G037082P05AtanMagnitude = q11EdgeS001G037082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G037082P05AtanMagnitude = N3.frac (59678480006325597293) (5323522209375000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt5 : (1 : Int) * 5323522209375000000 < (59678480006325597293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54354957796950597292 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5323522209375000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5323522209375000000 * (59678480006325597293 : Int) = (5323522209375000000 : Int) * 1 * (59678480006325597293 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G037082P05AtanMagnitude) = N3.frac (5323522209375000000) (59678480006325597293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G037082P05AtanReduced = N3.frac (5323522209375000000) (59678480006325597293) := rfl
  have hInt14 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5323522209375000000 : Int) * 59678480006325597293 = (5323522209375000000 : Int) * 59678480006325597293 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G037082P05AtanMagnitude) = q11EdgeS001G037082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G037082P05AtanIndex_exact : atIdx q11EdgeS001G037082P05AtanReduced = q11EdgeS001G037082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G037082P05AtanReduced = N3.frac (5323522209375000000) (59678480006325597293) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (59678480006325597293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 59678480006325597292 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5323522209375000000 : Int) * 8 < (1 : Int) * 59678480006325597293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17090302331325597292 rfl
  have hBridge13 : q11EdgeS001G037082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G037082P05AtanIndex]
theorem q11EdgeS001G037082P05AtanRatio_exact : (q11EdgeS001G037082P05AtanReduced - (q11EdgeS001G037082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G037082P05AtanReduced * ((q11EdgeS001G037082P05AtanIndex : Rat) / 4)) = q11EdgeS001G037082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G037082P05AtanReduced = N3.frac (5323522209375000000) (59678480006325597293) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G037082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G037082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G037082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5323522209375000000 : Int) * 1 - (0 : Int) * 59678480006325597293) * (59678480006325597293 : Int) = (5323522209375000000 : Int) * 59678480006325597293 * 1 := rfl
  have hBridge16 : (q11EdgeS001G037082P05AtanReduced - ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (5323522209375000000) (59678480006325597293) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5323522209375000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 59678480006325597293 * 1 := rfl
  have hBridge22 : (q11EdgeS001G037082P05AtanReduced * ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G037082P05AtanReduced * ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5323522209375000000 : Int) * 1 * (59678480006325597293 : Int) = (5323522209375000000 : Int) * 59678480006325597293 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P05AtanReduced - ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P05AtanReduced * ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5323522209375000000) (59678480006325597293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G037082P05AtanRatio = N3.frac (5323522209375000000) (59678480006325597293) := rfl
  have hInt35 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (59678480006325597293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5323522209375000000 : Int) * 59678480006325597293 = (5323522209375000000 : Int) * 59678480006325597293 := rfl
  have hBridge38 : ((q11EdgeS001G037082P05AtanReduced - ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G037082P05AtanReduced * ((q11EdgeS001G037082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G037082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G037082P05AtanDown_exact : rdn q11EdgeS001G037082P05AtanRatio = q11EdgeS001G037082P05AtanDown := by
  have hBridge1 : q11EdgeS001G037082P05AtanRatio = N3.frac (5323522209375000000) (59678480006325597293) := rfl
  have hInt2 : 0 < (59678480006325597293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (98080155012 : Int) * 59678480006325597293 ≤ (5323522209375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 30636814559072417484 rfl
  have hInt4 : (5323522209375000000 : Int) * 1099511627776 < ((98080155012 : Int)+1) * 59678480006325597293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29041665447253179808 rfl
  have hBridge5 : (rdn q11EdgeS001G037082P05AtanRatio) = N3.frac (98080155012) 1099511627776 := root129_rdn_cert (98080155012 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98080155012 : Int) * 274877906944 = (24520038753 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G037082P05AtanRatio) = q11EdgeS001G037082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G037082P05AtanUp_exact : rup q11EdgeS001G037082P05AtanRatio = q11EdgeS001G037082P05AtanUp := by
  have hBridge1 : q11EdgeS001G037082P05AtanRatio = N3.frac (5323522209375000000) (59678480006325597293) := rfl
  have hInt2 : 0 < (59678480006325597293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((98080155013 : Int)-1) * 59678480006325597293 < (5323522209375000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 30636814559072417483 rfl
  have hInt4 : (5323522209375000000 : Int) * 1099511627776 ≤ (98080155013 : Int) * 59678480006325597293 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29041665447253179809 rfl
  have hBridge5 : (rup q11EdgeS001G037082P05AtanRatio) = N3.frac (98080155013) 1099511627776 := root129_rup_cert (98080155013 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G037082P05AtanUp = N3.frac (98080155013) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (98080155013 : Int) * 1099511627776 = (98080155013 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G037082P05AtanRatio) = q11EdgeS001G037082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G037082P05AtanH0 : Rat := ((135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851 : Rat) / (55 * 2 ^ 380))
def q11EdgeS001G037082P05AtanH1 : Rat := ((1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943 : Rat) / (165 * 2 ^ 304))
def q11EdgeS001G037082P05AtanH2 : Rat := ((4718147347416809418893389208953331933266326918416865411114354207046331 : Rat) / (55 * 2 ^ 228))
def q11EdgeS001G037082P05AtanH3 : Rat := ((62412768532869459449385032359894239569067388551 : Rat) / (77 * 2 ^ 152))
def q11EdgeS001G037082P05AtanH4 : Rat := ((825725410281019961455415 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G037082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G037082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G037082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G037082P05AtanP1 : Rat := ((601232300448621795009 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G037082P05AtanP2 : Rat := ((361480279102741827488040696357097217310081 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G037082P05AtanP3 : Rat := ((217333619771751336918264280945569015967103093702667484771185729 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G037082P05AtanP4 : Rat := ((130667992180196129941249523280617886313087965132025859994842780723355213385304226561 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G037082P05AtanP5 : Rat := ((78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G037082P05AtanP6 : Rat := ((47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G037082P05AtanH6_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 6 0 = q11EdgeS001G037082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G037082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G037082P05AtanH5_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 5 1 = q11EdgeS001G037082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-601232300448621795009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH6)) = q11EdgeS001G037082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P05AtanDown ^ 2) 5 0 q11EdgeS001G037082P05AtanH6 q11EdgeS001G037082P05AtanH5 q11EdgeS001G037082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_9bd97c4853c7f91e : q11EdgeS001G037082P05AtanH4 = N3.frac (825725410281019961455415) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanH4_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 4 2 = q11EdgeS001G037082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH4 = N3.frac (825725410281019961455415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9bd97c4853c7f91e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-601232300448621795009 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-601232300448621795009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH5) = N3.frac (-601232300448621795009) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-601232300448621795009 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (825725410281019961455415 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH5)) = N3.frac (825725410281019961455415) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (825725410281019961455415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (825725410281019961455415 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH5)) = q11EdgeS001G037082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P05AtanDown ^ 2) 4 1 q11EdgeS001G037082P05AtanH5 q11EdgeS001G037082P05AtanH4 q11EdgeS001G037082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_b65d0186702fbfaa : q11EdgeS001G037082P05AtanH3 = N3.frac (62412768532869459449385032359894239569067388551) (((77 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanH3_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 3 3 = q11EdgeS001G037082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH3 = N3.frac (62412768532869459449385032359894239569067388551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b65d0186702fbfaa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P05AtanH4 = N3.frac (825725410281019961455415) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9bd97c4853c7f91e
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-601232300448621795009 : Int) * (825725410281019961455415 : Int) * (((11 * 2 ^ 152 : Nat) : Int) : Int) = (-55161420884682188168507185126220918824780415 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH4) = N3.frac (-55161420884682188168507185126220918824780415) (((11 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 152 : Nat) : Int) + (-55161420884682188168507185126220918824780415 : Int) * 7) * (((77 * 2 ^ 152 : Nat) : Int) : Int) = (62412768532869459449385032359894239569067388551 : Int) * 7 * ((11 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH4)) = N3.frac (62412768532869459449385032359894239569067388551) (((77 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (62412768532869459449385032359894239569067388551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) = (62412768532869459449385032359894239569067388551 : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH4)) = q11EdgeS001G037082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P05AtanDown ^ 2) 3 2 q11EdgeS001G037082P05AtanH4 q11EdgeS001G037082P05AtanH3 q11EdgeS001G037082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b2d82b026edc0070 : q11EdgeS001G037082P05AtanH2 = N3.frac (4718147347416809418893389208953331933266326918416865411114354207046331) (((55 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanH2_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 2 4 = q11EdgeS001G037082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH2 = N3.frac (4718147347416809418893389208953331933266326918416865411114354207046331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b2d82b026edc0070
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P05AtanH3 = N3.frac (62412768532869459449385032359894239569067388551) (((77 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_b65d0186702fbfaa
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-601232300448621795009 : Int) * (62412768532869459449385032359894239569067388551 : Int) * (((11 * 2 ^ 228 : Nat) : Int) : Int) = (-5360653200340636993601089272424613058762099990055069111976239363137 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((77 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH3) = N3.frac (-5360653200340636993601089272424613058762099990055069111976239363137) (((11 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 228 : Nat) : Int) + (-5360653200340636993601089272424613058762099990055069111976239363137 : Int) * 5) * (((55 * 2 ^ 228 : Nat) : Int) : Int) = (4718147347416809418893389208953331933266326918416865411114354207046331 : Int) * 5 * ((11 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH3)) = N3.frac (4718147347416809418893389208953331933266326918416865411114354207046331) (((55 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (4718147347416809418893389208953331933266326918416865411114354207046331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) = (4718147347416809418893389208953331933266326918416865411114354207046331 : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH3)) = q11EdgeS001G037082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P05AtanDown ^ 2) 2 3 q11EdgeS001G037082P05AtanH3 q11EdgeS001G037082P05AtanH2 q11EdgeS001G037082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0671f5a4f005ba6c : q11EdgeS001G037082P05AtanH1 = N3.frac (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943) (((165 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanH1_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 1 5 = q11EdgeS001G037082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH1 = N3.frac (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0671f5a4f005ba6c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P05AtanH2 = N3.frac (4718147347416809418893389208953331933266326918416865411114354207046331) (((55 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_b2d82b026edc0070
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-601232300448621795009 : Int) * (4718147347416809418893389208953331933266326918416865411114354207046331 : Int) * (((55 * 2 ^ 304 : Nat) : Int) : Int) = (-2836702583542971117698016829697802816225474591725024132511118404190428117022255849247561979 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((55 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH2) = N3.frac (-2836702583542971117698016829697802816225474591725024132511118404190428117022255849247561979) (((55 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 304 : Nat) : Int) + (-2836702583542971117698016829697802816225474591725024132511118404190428117022255849247561979 : Int) * 3) * (((165 * 2 ^ 304 : Nat) : Int) : Int) = (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943 : Int) * 3 * ((55 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH2)) = N3.frac (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943) (((165 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943 : Int) * ((165 * 2 ^ 304 : Nat) : Int) = (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943 : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH2)) = q11EdgeS001G037082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P05AtanDown ^ 2) 1 4 q11EdgeS001G037082P05AtanH2 q11EdgeS001G037082P05AtanH1 q11EdgeS001G037082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_1e99c3cd4bc62ca4 : q11EdgeS001G037082P05AtanH0 = N3.frac (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851) (((55 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanH0_exact : hsum (-q11EdgeS001G037082P05AtanDown ^ 2) 0 6 = q11EdgeS001G037082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge8 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (-601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G037082P05AtanH0 = N3.frac (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e99c3cd4bc62ca4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G037082P05AtanH1 = N3.frac (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943) (((165 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_0671f5a4f005ba6c
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-601232300448621795009 : Int) * (1784081551423718842563138155311159373276615762650848828162270240219284259440669533893647004943 : Int) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (-357549151783476207436574578341432158437802525387684922411171270392084881851009129216765921600712847719648451909829 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((165 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH1) = N3.frac (-357549151783476207436574578341432158437802525387684922411171270392084881851009129216765921600712847719648451909829) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 380 : Nat) : Int) + (-357549151783476207436574578341432158437802525387684922411171270392084881851009129216765921600712847719648451909829 : Int) * 1) * (((55 * 2 ^ 380 : Nat) : Int) : Int) = (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851 : Int) * 1 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH1)) = N3.frac (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851) (((55 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851 : Int) * ((55 * 2 ^ 380 : Nat) : Int) = (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851 : Int) * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G037082P05AtanDown ^ 2)) * q11EdgeS001G037082P05AtanH1)) = q11EdgeS001G037082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G037082P05AtanDown ^ 2) 0 5 q11EdgeS001G037082P05AtanH1 q11EdgeS001G037082P05AtanH0 q11EdgeS001G037082P05AtanH1_exact hBridge33
theorem q11EdgeS001G037082P05AtanP0_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G037082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G037082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_04e887761ca46d51 : q11EdgeS001G037082P05AtanP1 = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanP1_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G037082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP1 = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_04e887761ca46d51
  have hBridge2 : q11EdgeS001G037082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge10 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (601232300448621795009 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05AtanP0 * (q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (601232300448621795009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (601232300448621795009 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P05AtanP0 * (q11EdgeS001G037082P05AtanDown ^ 2)) = q11EdgeS001G037082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05AtanDown ^ 2) 0 q11EdgeS001G037082P05AtanP0 q11EdgeS001G037082P05AtanP1 q11EdgeS001G037082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c0ad3cbe78e86894 : q11EdgeS001G037082P05AtanP2 = N3.frac (361480279102741827488040696357097217310081) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanP2_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G037082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP2 = N3.frac (361480279102741827488040696357097217310081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c0ad3cbe78e86894
  have hBridge2 : q11EdgeS001G037082P05AtanP1 = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_04e887761ca46d51
  have hBridge3 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge10 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (601232300448621795009 : Int) * (601232300448621795009 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (361480279102741827488040696357097217310081 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05AtanP1 * (q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (361480279102741827488040696357097217310081) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (361480279102741827488040696357097217310081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (361480279102741827488040696357097217310081 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P05AtanP1 * (q11EdgeS001G037082P05AtanDown ^ 2)) = q11EdgeS001G037082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05AtanDown ^ 2) 1 q11EdgeS001G037082P05AtanP1 q11EdgeS001G037082P05AtanP2 q11EdgeS001G037082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_434222aab744120b : q11EdgeS001G037082P05AtanP3 = N3.frac (217333619771751336918264280945569015967103093702667484771185729) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanP3_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G037082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP3 = N3.frac (217333619771751336918264280945569015967103093702667484771185729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_434222aab744120b
  have hBridge2 : q11EdgeS001G037082P05AtanP2 = N3.frac (361480279102741827488040696357097217310081) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_c0ad3cbe78e86894
  have hBridge3 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge10 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (361480279102741827488040696357097217310081 : Int) * (601232300448621795009 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (217333619771751336918264280945569015967103093702667484771185729 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05AtanP2 * (q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (217333619771751336918264280945569015967103093702667484771185729) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (217333619771751336918264280945569015967103093702667484771185729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (217333619771751336918264280945569015967103093702667484771185729 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P05AtanP2 * (q11EdgeS001G037082P05AtanDown ^ 2)) = q11EdgeS001G037082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05AtanDown ^ 2) 2 q11EdgeS001G037082P05AtanP2 q11EdgeS001G037082P05AtanP3 q11EdgeS001G037082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f2ce8e00bb0a82c3 : q11EdgeS001G037082P05AtanP4 = N3.frac (130667992180196129941249523280617886313087965132025859994842780723355213385304226561) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanP4_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G037082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP4 = N3.frac (130667992180196129941249523280617886313087965132025859994842780723355213385304226561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f2ce8e00bb0a82c3
  have hBridge2 : q11EdgeS001G037082P05AtanP3 = N3.frac (217333619771751336918264280945569015967103093702667484771185729) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_434222aab744120b
  have hBridge3 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge10 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (217333619771751336918264280945569015967103093702667484771185729 : Int) * (601232300448621795009 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (130667992180196129941249523280617886313087965132025859994842780723355213385304226561 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05AtanP3 * (q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (130667992180196129941249523280617886313087965132025859994842780723355213385304226561) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (130667992180196129941249523280617886313087965132025859994842780723355213385304226561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (130667992180196129941249523280617886313087965132025859994842780723355213385304226561 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P05AtanP3 * (q11EdgeS001G037082P05AtanDown ^ 2)) = q11EdgeS001G037082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05AtanDown ^ 2) 3 q11EdgeS001G037082P05AtanP3 q11EdgeS001G037082P05AtanP4 q11EdgeS001G037082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ced2fa464d50f07e : q11EdgeS001G037082P05AtanP5 = N3.frac (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanP5_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G037082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP5 = N3.frac (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ced2fa464d50f07e
  have hBridge2 : q11EdgeS001G037082P05AtanP4 = N3.frac (130667992180196129941249523280617886313087965132025859994842780723355213385304226561) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_f2ce8e00bb0a82c3
  have hBridge3 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge10 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (130667992180196129941249523280617886313087965132025859994842780723355213385304226561 : Int) * (601232300448621795009 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05AtanP4 * (q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P05AtanP4 * (q11EdgeS001G037082P05AtanDown ^ 2)) = q11EdgeS001G037082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05AtanDown ^ 2) 4 q11EdgeS001G037082P05AtanP4 q11EdgeS001G037082P05AtanP5 q11EdgeS001G037082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_8220195aa79f2f2f : q11EdgeS001G037082P05AtanP6 = N3.frac (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanP6_exact : (q11EdgeS001G037082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G037082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G037082P05AtanP6 = N3.frac (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8220195aa79f2f2f
  have hBridge2 : q11EdgeS001G037082P05AtanP5 = N3.frac (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ced2fa464d50f07e
  have hBridge3 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (24520038753 : Int) * (24520038753 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (601232300448621795009 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G037082P05AtanDown ^ 2) = (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanDown) := pow_two q11EdgeS001G037082P05AtanDown
  have hBridge10 : (q11EdgeS001G037082P05AtanDown ^ 2) = N3.frac (601232300448621795009) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (78561817533501842857777878951827808055672727955056727351421958176191810431493845613024525961350235034049 : Int) * (601232300448621795009 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G037082P05AtanP5 * (q11EdgeS001G037082P05AtanDown ^ 2)) = N3.frac (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G037082P05AtanP5 * (q11EdgeS001G037082P05AtanDown ^ 2)) = q11EdgeS001G037082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G037082P05AtanDown ^ 2) 5 q11EdgeS001G037082P05AtanP5 q11EdgeS001G037082P05AtanP6 q11EdgeS001G037082P05AtanP5_exact hBridge19
def q11EdgeS001G037082P05AtanSeries : QI := ⟨((3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Rat) / (715 * 2 ^ 494)), ((3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G037082P05AtanShifted : QI := ⟨((3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Rat) / (715 * 2 ^ 494)), ((3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Rat) / (715 * 2 ^ 494))⟩
def q11EdgeS001G037082P05AtanPositive : QI := ⟨((1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501 : Rat) / (13637542724609375 * 2 ^ 494)), ((1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307 : Rat) / (13637542724609375 * 2 ^ 494))⟩
def q11EdgeS001G037082P05AtanValue : QI := ⟨((407321896339 : Rat) / 274877906944), ((814643792679 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_3b5e597a49bd02fc : q11EdgeS001G037082P05AtanSeries.lo = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4a77aa6dc8c5e985 : q11EdgeS001G037082P05AtanSeries.hi = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanSeries_exact : atser q11EdgeS001G037082P05AtanRatio = q11EdgeS001G037082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G037082P05AtanRatio q11EdgeS001G037082P05AtanDown q11EdgeS001G037082P05AtanUp q11EdgeS001G037082P05AtanH0 q11EdgeS001G037082P05AtanP6 q11EdgeS001G037082P05AtanSeries
    q11EdgeS001G037082P05AtanDown_exact q11EdgeS001G037082P05AtanUp_exact q11EdgeS001G037082P05AtanH0_exact q11EdgeS001G037082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05AtanDown = N3.frac (24520038753) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G037082P05AtanUp = N3.frac (98080155013) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G037082P05AtanH0 = N3.frac (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851) (((55 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_1e99c3cd4bc62ca4
  have hBridge7 : q11EdgeS001G037082P05AtanP6 = N3.frac (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_8220195aa79f2f2f
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (24520038753 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24520038753 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G037082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (24520038753 : Int) * (135086847148322546084772625765902240296523801216837287998661087306702583707670652347519774329566184667553135264769851 : Int) * (((55 * 2 ^ 418 : Nat) : Int) : Int) = (3312334727097456368942253206973489238080281817023718857822591672873463749157310818921975289994777441726757298378807662146035803 : Int) * 274877906944 * ((55 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanH0) = N3.frac (3312334727097456368942253206973489238080281817023718857822591672873463749157310818921975289994777441726757298378807662146035803) (((55 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (24520038753 : Int) * (47233902283092183636669492787794780593652352967110862236213615087591632652471931117425865544403695741384122380999100613261441 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) = N3.frac (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) / (13 : Rat)) = N3.frac (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((3312334727097456368942253206973489238080281817023718857822591672873463749157310818921975289994777441726757298378807662146035803 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanH0) - ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) / (13 : Rat))) = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((3312334727097456368942253206973489238080281817023718857822591672873463749157310818921975289994777441726757298378807662146035803 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (1158177114436835519442528435009582025567488040563192876479202081933972322077151932244028816753346061855159746640992577895316599040623073 : Int) * ((55 * 2 ^ 418 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (3253548167020425538053065723736300078681255913697667777468613895241841331592534212405353332423370890298763460862457132199326236296260158959661241509719 : Int) * ((55 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanH0) + ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) / (13 : Rat))) = N3.frac (3253548167020425538053065723736300078681255913697667777468613895241841331592534212405353332423370890298763460862457132199326236296260158959661241509719) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((98080155013 : Int) * 274877906944 - (24520038753 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G037082P05AtanUp - q11EdgeS001G037082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((3253548167020425538053065723736300078681255913697667777468613895241841331592534212405353332423370890298763460862457132199326236296260158959661241509719 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 494 : Nat) : Int)) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * ((715 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanH0) + ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P05AtanUp - q11EdgeS001G037082P05AtanDown)) = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G037082P05AtanSeries.lo = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b5e597a49bd02fc
  have hBridge52 : q11EdgeS001G037082P05AtanSeries.hi = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a77aa6dc8c5e985
  have hInt53 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanH0) - ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) / (13 : Rat))) = q11EdgeS001G037082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanH0) + ((q11EdgeS001G037082P05AtanDown * q11EdgeS001G037082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G037082P05AtanUp - q11EdgeS001G037082P05AtanDown)) = q11EdgeS001G037082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_65fb5d6cba0fe86e : q11EdgeS001G037082P05AtanShifted.lo = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9af85a8390cdae6 : q11EdgeS001G037082P05AtanShifted.hi = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanShifted_exact : atanS q11EdgeS001G037082P05AtanReduced = q11EdgeS001G037082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G037082P05AtanReduced q11EdgeS001G037082P05AtanRatio q11EdgeS001G037082P05AtanIndex q11EdgeS001G037082P05AtanSeries q11EdgeS001G037082P05AtanShifted
    q11EdgeS001G037082P05AtanIndex_exact q11EdgeS001G037082P05AtanRatio_exact q11EdgeS001G037082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05AtanSeries.lo = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_3b5e597a49bd02fc
  have hBridge5 : q11EdgeS001G037082P05AtanSeries.hi = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a77aa6dc8c5e985
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G037082P05AtanSeries.lo) = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 494 : Nat) : Int) + (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * 1) * (((715 * 2 ^ 494 : Nat) : Int) : Int) = (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * 1 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G037082P05AtanSeries.hi) = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G037082P05AtanShifted.lo = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65fb5d6cba0fe86e
  have hBridge17 : q11EdgeS001G037082P05AtanShifted.hi = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9af85a8390cdae6
  have hInt18 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G037082P05AtanSeries.lo) = q11EdgeS001G037082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * ((715 * 2 ^ 494 : Nat) : Int) = (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G037082P05AtanSeries.hi) = q11EdgeS001G037082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G037082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_b0e125395f2c7f62 : q11EdgeS001G037082P05AtanPositive.lo = N3.frac (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8dcd2897f29acfe2 : q11EdgeS001G037082P05AtanPositive.hi = N3.frac (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G037082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G037082P05AtanPositive_exact : atanP q11EdgeS001G037082P05AtanMagnitude = q11EdgeS001G037082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G037082P05AtanMagnitude q11EdgeS001G037082P05AtanReduced q11EdgeS001G037082P05AtanShifted q11EdgeS001G037082P05AtanPositive
    q11EdgeS001G037082P05AtanReduced_exact q11EdgeS001G037082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05AtanMagnitude = N3.frac (59678480006325597293) (5323522209375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt7 : (1 : Int) * 5323522209375000000 < (59678480006325597293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54354957796950597292 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G037082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G037082P05AtanShifted.lo = N3.frac (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_65fb5d6cba0fe86e
  have hBridge24 : q11EdgeS001G037082P05AtanShifted.hi = N3.frac (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279) (((715 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c9af85a8390cdae6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (3253548167053685678076832695047837136130211001189690406133665569680322323107040266229422421394777392779425281622517625188028976598498702330186648168279 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501 : Int) * 100000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P05AtanShifted.hi) = N3.frac (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 494 : Nat) : Int) - (3253548167020298138570477671829161400553404859674855353784151944025428619363521475449924845710824047128920592795653064627195727112691674133766772971689 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) = (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307 : Int) * 200000000000000000000 * ((715 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P05AtanShifted.lo) = N3.frac (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G037082P05AtanPositive.lo = N3.frac (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0e125395f2c7f62
  have hBridge46 : q11EdgeS001G037082P05AtanPositive.hi = N3.frac (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8dcd2897f29acfe2
  have hInt47 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G037082P05AtanShifted.hi) = q11EdgeS001G037082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) = (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G037082P05AtanShifted.lo) = q11EdgeS001G037082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G037082P05AtanValue_exact : atanI q11EdgeS001G037082P05AtanArgument = q11EdgeS001G037082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G037082P05AtanArgument q11EdgeS001G037082P05AtanMagnitude q11EdgeS001G037082P05AtanPositive q11EdgeS001G037082P05AtanValue
    q11EdgeS001G037082P05AtanMagnitude_exact q11EdgeS001G037082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05AtanArgument = N3.frac (59678480006325597293) (5323522209375000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5323522209375000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5323522209374999999 rfl
  have hInt7 : (0 : Int) * 5323522209375000000 ≤ (59678480006325597293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59678480006325597293 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G037082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G037082P05AtanPositive.lo = N3.frac (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_b0e125395f2c7f62
  have hBridge10 : q11EdgeS001G037082P05AtanPositive.hi = N3.frac (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307) (((13637542724609375 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8dcd2897f29acfe2
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1629287585356 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) ≤ (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 249246783923422496517905930258644323640677159605339976220198698002448287936579583602268456623813821170054962192018970775574143002901936327952382360815634576127819776 rfl
  have hInt13 : (1033598579939606211704507218713898059093844878212433172887028605643601228013300849202365289954605230581098726460273965385907033705295902331082239767727627231179954501 : Int) * 1099511627776 < ((1629287585356 : Int)+1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 448268907787807017681419700773266272800025237896364515299894185163845709955961797143362438279435166135968867730420321527627514062939039920171828839184365423872180223 rfl
  have hBridge14 : (rdn q11EdgeS001G037082P05AtanPositive.lo) = N3.frac (1629287585356) 1099511627776 := root129_rdn_cert (1629287585356 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1629287585358 : Int)-1) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) < (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 251918548555140546813085631868606409588040351611606100083646726796372054156511713865213264462372974966132181681654498170299304443017911646836006965495658191867871231 rfl
  have hInt17 : (1033598579940243028486298993019368035239533395968629466217085084429031764778753463405708539265432404069042134551635618963505291921333556331134698919691010274041669307 : Int) * 1099511627776 ≤ (1629287585358 : Int) * ((13637542724609375 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 445597143156088967386239999163304186852662045890098391436446156369921943736029666880417630440876012339891648240784794132902352622823064601288204234504341808132128768 rfl
  have hBridge18 : (rup q11EdgeS001G037082P05AtanPositive.hi) = N3.frac (1629287585358) 1099511627776 := root129_rup_cert (1629287585358 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G037082P05AtanValue.lo = N3.frac (407321896339) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G037082P05AtanValue.hi = N3.frac (814643792679) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1629287585356 : Int) * 274877906944 = (407321896339 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G037082P05AtanPositive.lo) = q11EdgeS001G037082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1629287585358 : Int) * 549755813888 = (814643792679 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G037082P05AtanPositive.hi) = q11EdgeS001G037082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G037082P05 : EV := ⟨⟨((-371247866183 : Rat) / 549755813888), ((-185623933091 : Rat) / 274877906944)⟩, ⟨((932904895011 : Rat) / 2199023255552), ((932904895013 : Rat) / 2199023255552)⟩, ⟨((407321896339 : Rat) / 274877906944), ((814643792679 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G037082P05AtU_exact : edge q11EdgeS001G037082P05U q11EdgeS001G037082Y = q11EdgeS001G037082P05 := by
  refine q11Edge082_exact q11EdgeS001G037082P05U q11EdgeS001G037082Y q11EdgeS001G037082P05LogArgument q11EdgeS001G037082P05AtanArgument q11EdgeS001G037082P05LogValue q11EdgeS001G037082P05AtanValue q11EdgeS001G037082P05
    q11EdgeS001G037082P05LogArgument_exact q11EdgeS001G037082P05AtanArgument_exact q11EdgeS001G037082P05LogValue_exact q11EdgeS001G037082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G037082P05U = N3.frac (59678480006325597293) (39200846170185722500) := rfl
  have hBridge5 : q11EdgeS001G037082Y = N3.frac (2129408883750000) (15680338468074289) := rfl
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
  have hInt17 : 0 < (39200846170185722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39200846170185722499 rfl
  have hInt18 : (0 : Int) * 39200846170185722500 ≤ (59678480006325597293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 59678480006325597293 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G037082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (15680338468074289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15680338468074288 rfl
  have hInt22 : (0 : Int) * 15680338468074289 ≤ (2129408883750000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2129408883750000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G037082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G037082P05LogValue.lo = N3.frac (932904895011) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G037082P05LogValue.hi = N3.frac (932904895013) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (932904895011 : Int) * (2199023255552 : Int) = (932904895011 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) = N3.frac (932904895011) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (932904895013 : Int) * (2199023255552 : Int) = (932904895013 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) = N3.frac (932904895013) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G037082P05AtanValue.lo = N3.frac (407321896339) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G037082P05AtanValue.hi = N3.frac (814643792679) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((932904895011 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266118360541 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1266118360541) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (59678480006325597293 : Int) * (-1266118360541 : Int) * (86203572365554958532419256320000 : Int) = (-75560019265187812554055747615513 : Int) * 39200846170185722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) - (1 : Rat))) = N3.frac (-75560019265187812554055747615513) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (2129408883750000 : Int) * (407321896339 : Int) * (269386163642359245413810176 : Int) = (54209679038135200099453125 : Int) * 15680338468074289 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.lo) = N3.frac (54209679038135200099453125) (269386163642359245413810176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (269386163642359245413810176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-75560019265187812554055747615513 : Int) * 269386163642359245413810176 + (54209679038135200099453125 : Int) * 86203572365554958532419256320000) * (86203572365554958532419256320000 : Int) = (-58212921972984548522230747615513 : Int) * 86203572365554958532419256320000 * 269386163642359245413810176 := rfl
  have hBridge57 : ((q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.lo)) = N3.frac (-58212921972984548522230747615513) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((932904895013 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1266118360539 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1266118360539) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (39200846170185722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (59678480006325597293 : Int) * (-1266118360539 : Int) * (86203572365554958532419256320000 : Int) = (-75560019265068455594043096420927 : Int) * 39200846170185722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) - (1 : Rat))) = N3.frac (-75560019265068455594043096420927) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (15680338468074289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (2129408883750000 : Int) * (814643792679 : Int) * (538772327284718490827620352 : Int) = (108419358076403488254140625 : Int) * 15680338468074289 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.hi) = N3.frac (108419358076403488254140625) (538772327284718490827620352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538772327284718490827620352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (86203572365554958532419256320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-75560019265068455594043096420927 : Int) * 538772327284718490827620352 + (108419358076403488254140625 : Int) * 86203572365554958532419256320000) * (86203572365554958532419256320000 : Int) = (-58212921972843897473380596420927 : Int) * 86203572365554958532419256320000 * 538772327284718490827620352 := rfl
  have hBridge77 : ((q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.hi)) = N3.frac (-58212921972843897473380596420927) (86203572365554958532419256320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (86203572365554958532419256320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-742495732366 : Int) * 86203572365554958532419256320000 ≤ (-58212921972984548522230747615513 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 14689564977011641669344833830912 rfl
  have hInt80 : (-58212921972984548522230747615513 : Int) * 1099511627776 < ((-742495732366 : Int)+1) * 86203572365554958532419256320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71514007388543316863074422489087 rfl
  have hBridge81 : (rdn ((q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.lo))) = N3.frac (-742495732366) 1099511627776 := root129_rdn_cert (-742495732366 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (86203572365554958532419256320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-742495732364 : Int)-1) * 86203572365554958532419256320000 < (-58212921972843897473380596420927 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 83133456281088116199889355931647 rfl
  have hInt84 : (-58212921972843897473380596420927 : Int) * 1099511627776 ≤ (-742495732364 : Int) * 86203572365554958532419256320000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3070116084466842332529900388352 rfl
  have hBridge85 : (rup ((q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.hi))) = N3.frac (-742495732364) 1099511627776 := root129_rup_cert (-742495732364 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G037082P05.g.lo = N3.frac (-371247866183) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-742495732366 : Int) * 549755813888 = (-371247866183 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.lo))) = q11EdgeS001G037082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G037082P05.g.hi = N3.frac (-185623933091) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-742495732364 : Int) * 274877906944 = (-185623933091 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G037082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G037082Y * q11EdgeS001G037082P05AtanValue.hi))) = q11EdgeS001G037082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G037082P05.l.lo = N3.frac (932904895011) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (932904895011 : Int) * 2199023255552 = (932904895011 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.lo) = q11EdgeS001G037082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G037082P05.l.hi = N3.frac (932904895013) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (932904895013 : Int) * 2199023255552 = (932904895013 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G037082P05LogValue.hi) = q11EdgeS001G037082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G037082P05.a.lo = N3.frac (407321896339) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (407321896339 : Int) * 274877906944 = (407321896339 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G037082P05AtanValue.lo = q11EdgeS001G037082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G037082P05.a.hi = N3.frac (814643792679) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (814643792679 : Int) * 549755813888 = (814643792679 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G037082P05AtanValue.hi = q11EdgeS001G037082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G037082P05_exact : edge (q11EdgeS001G037082X - pinnedEdge 5) q11EdgeS001G037082Y = q11EdgeS001G037082P05 := by
  rw [q11EdgeS001G037082P05U_exact]
  exact q11EdgeS001G037082P05AtU_exact

end Li2Lean.P0.Q11Data
end
