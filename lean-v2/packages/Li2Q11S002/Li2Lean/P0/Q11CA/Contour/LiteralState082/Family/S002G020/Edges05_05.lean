/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S002G020.Coordinates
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
def q11EdgeS002G020082P05U : Rat := ((953302713101090666893 : Rat) / 628728332909587722500)
def q11EdgeS002G020082P05LogArgument : Rat := ((921005906937880992752777934350871486273449 : Rat) / 395299316603269367977557564922737006250000)
def q11EdgeS002G020082P05AtanArgument : Rat := ((953302713101090666893 : Rat) / 110543403837500000000)
theorem q11EdgeS002G020082P05U_exact : q11EdgeS002G020082X - pinnedEdge 5 = q11EdgeS002G020082P05U := by
  have hBridge1 : q11EdgeS002G020082X = N3.frac (3006880008793959848161) (1257456665819175445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1257456665819175445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3006880008793959848161 : Int) * 32 - (28 : Int) * 1257456665819175445000) * (628728332909587722500 : Int) = (953302713101090666893 : Int) * 1257456665819175445000 * 32 := rfl
  have hBridge7 : (q11EdgeS002G020082X - pinnedEdge 5) = N3.frac (953302713101090666893) (628728332909587722500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS002G020082P05U = N3.frac (953302713101090666893) (628728332909587722500) := rfl
  have hInt9 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (953302713101090666893 : Int) * 628728332909587722500 = (953302713101090666893 : Int) * 628728332909587722500 := rfl
  have hBridge12 : (q11EdgeS002G020082X - pinnedEdge 5) = q11EdgeS002G020082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS002G020082P05LogArgument_exact : q11EdgeS002G020082P05U ^ 2 + q11EdgeS002G020082Y ^ 2 = q11EdgeS002G020082P05LogArgument := by
  have hBridge1 : q11EdgeS002G020082P05U = N3.frac (953302713101090666893) (628728332909587722500) := rfl
  have hInt2 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (953302713101090666893 : Int) * (953302713101090666893 : Int) * (395299316603269367977557564922737006250000 : Int) = (908786062805900383026371684350871486273449 : Int) * 628728332909587722500 * 628728332909587722500 := rfl
  have hBridge6 : (q11EdgeS002G020082P05U * q11EdgeS002G020082P05U) = N3.frac (908786062805900383026371684350871486273449) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05U ^ 2) = (q11EdgeS002G020082P05U * q11EdgeS002G020082P05U) := pow_two q11EdgeS002G020082P05U
  have hBridge8 : (q11EdgeS002G020082P05U ^ 2) = N3.frac (908786062805900383026371684350871486273449) (395299316603269367977557564922737006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt10 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44217361535000000 : Int) * (44217361535000000 : Int) * (63247890656523098876409210387637921 : Int) = (1955175061116897556225000000000000 : Int) * 251491333163835089 * 251491333163835089 := rfl
  have hBridge14 : (q11EdgeS002G020082Y * q11EdgeS002G020082Y) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS002G020082Y ^ 2) = (q11EdgeS002G020082Y * q11EdgeS002G020082Y) := pow_two q11EdgeS002G020082Y
  have hBridge16 : (q11EdgeS002G020082Y ^ 2) = N3.frac (1955175061116897556225000000000000) (63247890656523098876409210387637921) := hBridge15.trans hBridge14
  have hInt17 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (63247890656523098876409210387637921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((908786062805900383026371684350871486273449 : Int) * 63247890656523098876409210387637921 + (1955175061116897556225000000000000 : Int) * 395299316603269367977557564922737006250000) * (395299316603269367977557564922737006250000 : Int) = (921005906937880992752777934350871486273449 : Int) * 395299316603269367977557564922737006250000 * 63247890656523098876409210387637921 := rfl
  have hBridge21 : ((q11EdgeS002G020082P05U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = N3.frac (921005906937880992752777934350871486273449) (395299316603269367977557564922737006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS002G020082P05LogArgument = N3.frac (921005906937880992752777934350871486273449) (395299316603269367977557564922737006250000) := rfl
  have hInt23 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (921005906937880992752777934350871486273449 : Int) * 395299316603269367977557564922737006250000 = (921005906937880992752777934350871486273449 : Int) * 395299316603269367977557564922737006250000 := rfl
  have hBridge26 : ((q11EdgeS002G020082P05U ^ 2) + (q11EdgeS002G020082Y ^ 2)) = q11EdgeS002G020082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS002G020082P05AtanArgument_exact : q11EdgeS002G020082P05U / q11EdgeS002G020082Y = q11EdgeS002G020082P05AtanArgument := by
  have hBridge1 : q11EdgeS002G020082P05U = N3.frac (953302713101090666893) (628728332909587722500) := rfl
  have hBridge2 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
  have hInt3 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (44217361535000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (953302713101090666893 : Int) * 251491333163835089 * (110543403837500000000 : Int) = (953302713101090666893 : Int) * 628728332909587722500 * (44217361535000000 : Int) := rfl
  have hBridge8 : (q11EdgeS002G020082P05U / q11EdgeS002G020082Y) = N3.frac (953302713101090666893) (110543403837500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS002G020082P05AtanArgument = N3.frac (953302713101090666893) (110543403837500000000) := rfl
  have hInt10 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (953302713101090666893 : Int) * 110543403837500000000 = (953302713101090666893 : Int) * 110543403837500000000 := rfl
  have hBridge13 : (q11EdgeS002G020082P05U / q11EdgeS002G020082Y) = q11EdgeS002G020082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS002G020082P05LogK : Int := 1
def q11EdgeS002G020082P05LogDown : Rat := ((640436664949 : Rat) / 549755813888)
def q11EdgeS002G020082P05LogUp : Rat := ((1280873329899 : Rat) / 1099511627776)
def q11EdgeS002G020082P05LogY : Rat := ((90680851061 : Rat) / 1190192478837)
theorem q11EdgeS002G020082P05LogK_exact : logRed q11EdgeS002G020082P05LogArgument = q11EdgeS002G020082P05LogK := by
  have hBridge1 : q11EdgeS002G020082P05LogArgument = N3.frac (921005906937880992752777934350871486273449) (395299316603269367977557564922737006250000) := rfl
  have hInt2 : (395299316603269367977557564922737006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (85473387850253529894176819692427231449049 : Int) * 921005906937880992752777934350871486273449 + (-199144020213631038182814031776617081280852 : Int) * 395299316603269367977557564922737006250000 = 1 := rfl
  have hBridge4 : q11EdgeS002G020082P05LogArgument.num = (921005906937880992752777934350871486273449 : Int) ∧ q11EdgeS002G020082P05LogArgument.den = (395299316603269367977557564922737006250000 : Nat) := N3.canonical hInt2 (85473387850253529894176819692427231449049) (-199144020213631038182814031776617081280852) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 921005906937880992752777934350871486273449 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (921005906937880992752777934350871486273449 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 921005906937880992752777934350871486273449 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 395299316603269367977557564922737006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (395299316603269367977557564922737006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 395299316603269367977557564922737006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (790598633206538735955115129845474012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (921005906937880992752777934350871486273449 : Int) * 1 * (790598633206538735955115129845474012500000 : Int) = (921005906937880992752777934350871486273449 : Int) * 395299316603269367977557564922737006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS002G020082P05LogArgument / pow2z (1 : Int)) = N3.frac (921005906937880992752777934350871486273449) (790598633206538735955115129845474012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (790598633206538735955115129845474012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790598633206538735955115129845474012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (921005906937880992752777934350871486273449 : Int) * 3 ≤ (4 : Int) * 790598633206538735955115129845474012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 399376812012511965562126716329281591179653 rfl
  have hBridge42 : (q11EdgeS002G020082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (790598633206538735955115129845474012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 790598633206538735955115129845474012499999 rfl
  have hInt45 : (2 : Int) * 790598633206538735955115129845474012500000 ≤ (921005906937880992752777934350871486273449 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1181820454400565506348103543361666433820347 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS002G020082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS002G020082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS002G020082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 921005906937880992752777934350871486273449 : Int) - (Nat.log2 395299316603269367977557564922737006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS002G020082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS002G020082P05LogDown_exact : rdn (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK) = q11EdgeS002G020082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogArgument = N3.frac (921005906937880992752777934350871486273449) (395299316603269367977557564922737006250000) := rfl
  have hInt10 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790598633206538735955115129845474012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921005906937880992752777934350871486273449 : Int) * 1 * (790598633206538735955115129845474012500000 : Int) = (921005906937880992752777934350871486273449 : Int) * 395299316603269367977557564922737006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK) = N3.frac (921005906937880992752777934350871486273449) (790598633206538735955115129845474012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790598633206538735955115129845474012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1280873329898 : Int) * 790598633206538735955115129845474012500000 ≤ (921005906937880992752777934350871486273449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 513914148025629912848633221606074514719424 rfl
  have hInt18 : (921005906937880992752777934350871486273449 : Int) * 1099511627776 < ((1280873329898 : Int)+1) * 790598633206538735955115129845474012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 276684485180908823106481908239399497780575 rfl
  have hBridge19 : (rdn (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK)) = N3.frac (1280873329898) 1099511627776 := root129_rdn_cert (1280873329898 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P05LogDown = N3.frac (640436664949) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280873329898 : Int) * 549755813888 = (640436664949 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK)) = q11EdgeS002G020082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P05LogUp_exact : rup (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK) = q11EdgeS002G020082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS002G020082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS002G020082P05LogK]
  have hBridge8 : pow2z q11EdgeS002G020082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogArgument = N3.frac (921005906937880992752777934350871486273449) (395299316603269367977557564922737006250000) := rfl
  have hInt10 : (395299316603269367977557564922737006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (790598633206538735955115129845474012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (921005906937880992752777934350871486273449 : Int) * 1 * (790598633206538735955115129845474012500000 : Int) = (921005906937880992752777934350871486273449 : Int) * 395299316603269367977557564922737006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK) = N3.frac (921005906937880992752777934350871486273449) (790598633206538735955115129845474012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (790598633206538735955115129845474012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1280873329899 : Int)-1) * 790598633206538735955115129845474012500000 < (921005906937880992752777934350871486273449 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 513914148025629912848633221606074514719423 rfl
  have hInt18 : (921005906937880992752777934350871486273449 : Int) * 1099511627776 ≤ (1280873329899 : Int) * 790598633206538735955115129845474012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 276684485180908823106481908239399497780576 rfl
  have hBridge19 : (rup (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK)) = N3.frac (1280873329899) 1099511627776 := root129_rup_cert (1280873329899 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS002G020082P05LogUp = N3.frac (1280873329899) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1280873329899 : Int) * 1099511627776 = (1280873329899 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS002G020082P05LogArgument / pow2z q11EdgeS002G020082P05LogK)) = q11EdgeS002G020082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS002G020082P05LogY_exact : logCoordinate q11EdgeS002G020082P05LogDown = q11EdgeS002G020082P05LogY := by
  have hBridge1 : q11EdgeS002G020082P05LogDown = N3.frac (640436664949) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((640436664949 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (90680851061 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS002G020082P05LogDown - (1 : Rat)) = N3.frac (90680851061) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((640436664949 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1190192478837 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS002G020082P05LogDown + (1 : Rat)) = N3.frac (1190192478837) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (90680851061 : Int) * 549755813888 * (1190192478837 : Int) = (90680851061 : Int) * 549755813888 * (1190192478837 : Int) := rfl
  have hBridge19 : ((q11EdgeS002G020082P05LogDown - (1 : Rat)) / (q11EdgeS002G020082P05LogDown + (1 : Rat))) = N3.frac (90680851061) (1190192478837) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS002G020082P05LogDown = ((q11EdgeS002G020082P05LogDown - (1 : Rat)) / (q11EdgeS002G020082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS002G020082P05LogDown = N3.frac (90680851061) (1190192478837) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt23 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (90680851061 : Int) * 1190192478837 = (90680851061 : Int) * 1190192478837 := rfl
  have hBridge26 : logCoordinate q11EdgeS002G020082P05LogDown = q11EdgeS002G020082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS002G020082P05LogH0 : Rat := ((733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516 : Rat) / 732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955)
def q11EdgeS002G020082P05LogH1 : Rat := ((172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041 : Rat) / 516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195)
def q11EdgeS002G020082P05LogH2 : Rat := ((73261843049784407469243457479868844606512333249433909438125858438202298656 : Rat) / 364789797858939014162011688659967376239873129481185345531496334826597821155)
def q11EdgeS002G020082P05LogH3 : Rat := ((7391046066593933707349561835069200473432513968685 : Rat) / 51503681834599211890679030258039770701990398267199)
def q11EdgeS002G020082P05LogH4 : Rat := ((579857283489782037223324 : Rat) / 5194046501160596540532753)
def q11EdgeS002G020082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P05LogP1 : Rat := ((8223016749147264825721 : Rat) / 1416558136680162692872569)
def q11EdgeS002G020082P05LogP2 : Rat := ((67618004456756451257906384930952636503169841 : Rat) / 2006636954594774489247234945118432624752872659761)
def q11EdgeS002G020082P05LogP3 : Rat := ((556023983191822698549492362036702753491464274767811678498928280361 : Rat) / 2842517905394329980483207963584161373297712697255989705440231180466996009)
def q11EdgeS002G020082P05LogP4 : Rat := ((4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281 : Rat) / 4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121)
def q11EdgeS002G020082P05LogP5 : Rat := ((37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601 : Rat) / 5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849)
def q11EdgeS002G020082P05LogP6 : Rat := ((309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321 : Rat) / 8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081)
theorem q11EdgeS002G020082P05LogH6_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 6 0 = q11EdgeS002G020082P05LogH6 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS002G020082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS002G020082P05LogH5_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 5 1 = q11EdgeS002G020082P05LogH5 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8223016749147264825721 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1416558136680162692872569 * 1 := rfl
  have hBridge23 : ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH6)) = q11EdgeS002G020082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 5 0 q11EdgeS002G020082P05LogH6 q11EdgeS002G020082P05LogH5 q11EdgeS002G020082P05LogH6_exact hBridge32
theorem q11EdgeS002G020082P05LogH4_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 4 2 = q11EdgeS002G020082P05LogH4 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH4 = N3.frac (579857283489782037223324) (5194046501160596540532753) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15582139503481789621598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8223016749147264825721 : Int) * (1 : Int) * (15582139503481789621598259 : Int) = (8223016749147264825721 : Int) * 1416558136680162692872569 * 11 := rfl
  have hBridge23 : ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH5) = N3.frac (8223016749147264825721) (15582139503481789621598259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15582139503481789621598259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5194046501160596540532753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15582139503481789621598259 + (8223016749147264825721 : Int) * 9) * (5194046501160596540532753 : Int) = (579857283489782037223324 : Int) * 9 * 15582139503481789621598259 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH5)) = N3.frac (579857283489782037223324) (5194046501160596540532753) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5194046501160596540532753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5194046501160596540532753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (579857283489782037223324 : Int) * 5194046501160596540532753 = (579857283489782037223324 : Int) * 5194046501160596540532753 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH5)) = q11EdgeS002G020082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 4 1 q11EdgeS002G020082P05LogH5 q11EdgeS002G020082P05LogH4 q11EdgeS002G020082P05LogH5_exact hBridge32
theorem q11EdgeS002G020082P05LogH3_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 3 3 = q11EdgeS002G020082P05LogH3 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH3 = N3.frac (7391046066593933707349561835069200473432513968685) (51503681834599211890679030258039770701990398267199) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P05LogH4 = N3.frac (579857283489782037223324) (5194046501160596540532753) := rfl
  have hInt19 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5194046501160596540532753 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7357668833514173127239861465434252957427199752457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8223016749147264825721 : Int) * (579857283489782037223324 : Int) * (7357668833514173127239861465434252957427199752457 : Int) = (4768176154251511444242909947849645143616316604 : Int) * 1416558136680162692872569 * 5194046501160596540532753 := rfl
  have hBridge23 : ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH4) = N3.frac (4768176154251511444242909947849645143616316604) (7357668833514173127239861465434252957427199752457) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7357668833514173127239861465434252957427199752457 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (51503681834599211890679030258039770701990398267199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 7357668833514173127239861465434252957427199752457 + (4768176154251511444242909947849645143616316604 : Int) * 7) * (51503681834599211890679030258039770701990398267199 : Int) = (7391046066593933707349561835069200473432513968685 : Int) * 7 * 7357668833514173127239861465434252957427199752457 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH4)) = N3.frac (7391046066593933707349561835069200473432513968685) (51503681834599211890679030258039770701990398267199) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (51503681834599211890679030258039770701990398267199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (51503681834599211890679030258039770701990398267199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (7391046066593933707349561835069200473432513968685 : Int) * 51503681834599211890679030258039770701990398267199 = (7391046066593933707349561835069200473432513968685 : Int) * 51503681834599211890679030258039770701990398267199 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH4)) = q11EdgeS002G020082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 3 2 q11EdgeS002G020082P05LogH4 q11EdgeS002G020082P05LogH3 q11EdgeS002G020082P05LogH4_exact hBridge32
theorem q11EdgeS002G020082P05LogH2_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 2 4 = q11EdgeS002G020082P05LogH2 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH2 = N3.frac (73261843049784407469243457479868844606512333249433909438125858438202298656) (364789797858939014162011688659967376239873129481185345531496334826597821155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P05LogH3 = N3.frac (7391046066593933707349561835069200473432513968685) (51503681834599211890679030258039770701990398267199) := rfl
  have hInt19 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (51503681834599211890679030258039770701990398267199 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (72957959571787802832402337731993475247974625896237069106299266965319564231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8223016749147264825721 : Int) * (7391046066593933707349561835069200473432513968685 : Int) * (72957959571787802832402337731993475247974625896237069106299266965319564231 : Int) = (60776695599320927368223949575073871707541470639368066365318294576546885 : Int) * 1416558136680162692872569 * 51503681834599211890679030258039770701990398267199 := rfl
  have hBridge23 : ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH3) = N3.frac (60776695599320927368223949575073871707541470639368066365318294576546885) (72957959571787802832402337731993475247974625896237069106299266965319564231) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (72957959571787802832402337731993475247974625896237069106299266965319564231 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (364789797858939014162011688659967376239873129481185345531496334826597821155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 72957959571787802832402337731993475247974625896237069106299266965319564231 + (60776695599320927368223949575073871707541470639368066365318294576546885 : Int) * 5) * (364789797858939014162011688659967376239873129481185345531496334826597821155 : Int) = (73261843049784407469243457479868844606512333249433909438125858438202298656 : Int) * 5 * 72957959571787802832402337731993475247974625896237069106299266965319564231 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH3)) = N3.frac (73261843049784407469243457479868844606512333249433909438125858438202298656) (364789797858939014162011688659967376239873129481185345531496334826597821155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (364789797858939014162011688659967376239873129481185345531496334826597821155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (364789797858939014162011688659967376239873129481185345531496334826597821155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (73261843049784407469243457479868844606512333249433909438125858438202298656 : Int) * 364789797858939014162011688659967376239873129481185345531496334826597821155 = (73261843049784407469243457479868844606512333249433909438125858438202298656 : Int) * 364789797858939014162011688659967376239873129481185345531496334826597821155 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH3)) = q11EdgeS002G020082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 2 3 q11EdgeS002G020082P05LogH3 q11EdgeS002G020082P05LogH2 q11EdgeS002G020082P05LogH3_exact hBridge32
theorem q11EdgeS002G020082P05LogH1_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 1 5 = q11EdgeS002G020082P05LogH1 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH1 = N3.frac (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041) (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P05LogH2 = N3.frac (73261843049784407469243457479868844606512333249433909438125858438202298656) (364789797858939014162011688659967376239873129481185345531496334826597821155) := rfl
  have hInt19 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (364789797858939014162011688659967376239873129481185345531496334826597821155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8223016749147264825721 : Int) * (73261843049784407469243457479868844606512333249433909438125858438202298656 : Int) * (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) = (602433362471775316007355409108212227956121590052080301655873071402653784874353568104117432530976 : Int) * 1416558136680162692872569 * 364789797858939014162011688659967376239873129481185345531496334826597821155 := rfl
  have hBridge23 : ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH2) = N3.frac (602433362471775316007355409108212227956121590052080301655873071402653784874353568104117432530976) (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 + (602433362471775316007355409108212227956121590052080301655873071402653784874353568104117432530976 : Int) * 3) * (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) = (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041 : Int) * 3 * 516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH2)) = N3.frac (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041) (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041 : Int) * 516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 = (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041 : Int) * 516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH2)) = q11EdgeS002G020082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 1 4 q11EdgeS002G020082P05LogH2 q11EdgeS002G020082P05LogH1 q11EdgeS002G020082P05LogH2_exact hBridge32
theorem q11EdgeS002G020082P05LogH0_exact : hsum (q11EdgeS002G020082P05LogY ^ 2) 0 6 = q11EdgeS002G020082P05LogH0 := by
  have hBridge1 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt2 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge6 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge8 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS002G020082P05LogH0 = N3.frac (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516) (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS002G020082P05LogH1 = N3.frac (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041) (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195) := rfl
  have hInt19 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8223016749147264825721 : Int) * (172851085474135726010405003729978970644598464787446273348739147084308795920158526801913778588330041 : Int) * (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) = (1421357370962103566260869566289046648535234210381829198631261755259598741489947352752231907865891443175935713892293784561 : Int) * 1416558136680162692872569 * 516745956334991852083192944962612275249927029592182579141249822038718426405852519701428983467397195 := rfl
  have hBridge23 : ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH1) = N3.frac (1421357370962103566260869566289046648535234210381829198631261755259598741489947352752231907865891443175935713892293784561) (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 + (1421357370962103566260869566289046648535234210381829198631261755259598741489947352752231907865891443175935713892293784561 : Int) * 1) * (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) = (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516 : Int) * 1 * 732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH1)) = N3.frac (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516) (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516 : Int) * 732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 = (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516 : Int) * 732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS002G020082P05LogY ^ 2) * q11EdgeS002G020082P05LogH1)) = q11EdgeS002G020082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 0 5 q11EdgeS002G020082P05LogH1 q11EdgeS002G020082P05LogH0 q11EdgeS002G020082P05LogH1_exact hBridge32
theorem q11EdgeS002G020082P05LogP0_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P05LogP0 := by
  have hBridge1 : q11EdgeS002G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS002G020082P05LogP1_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P05LogP1 := by
  have hBridge1 : q11EdgeS002G020082P05LogP1 = N3.frac (8223016749147264825721) (1416558136680162692872569) := rfl
  have hBridge2 : q11EdgeS002G020082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt4 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge8 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge10 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8223016749147264825721 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1 * 1416558136680162692872569 := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogP0 * (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8223016749147264825721 : Int) * 1416558136680162692872569 = (8223016749147264825721 : Int) * 1416558136680162692872569 := rfl
  have hBridge19 : (q11EdgeS002G020082P05LogP0 * (q11EdgeS002G020082P05LogY ^ 2)) = q11EdgeS002G020082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 0 q11EdgeS002G020082P05LogP0 q11EdgeS002G020082P05LogP1 q11EdgeS002G020082P05LogP0_exact hBridge19
theorem q11EdgeS002G020082P05LogP2_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P05LogP2 := by
  have hBridge1 : q11EdgeS002G020082P05LogP2 = N3.frac (67618004456756451257906384930952636503169841) (2006636954594774489247234945118432624752872659761) := rfl
  have hBridge2 : q11EdgeS002G020082P05LogP1 = N3.frac (8223016749147264825721) (1416558136680162692872569) := rfl
  have hBridge3 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt4 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge8 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge10 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge9.trans hBridge8
  have hInt11 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2006636954594774489247234945118432624752872659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8223016749147264825721 : Int) * (8223016749147264825721 : Int) * (2006636954594774489247234945118432624752872659761 : Int) = (67618004456756451257906384930952636503169841 : Int) * 1416558136680162692872569 * 1416558136680162692872569 := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogP1 * (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (67618004456756451257906384930952636503169841) (2006636954594774489247234945118432624752872659761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2006636954594774489247234945118432624752872659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2006636954594774489247234945118432624752872659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (67618004456756451257906384930952636503169841 : Int) * 2006636954594774489247234945118432624752872659761 = (67618004456756451257906384930952636503169841 : Int) * 2006636954594774489247234945118432624752872659761 := rfl
  have hBridge19 : (q11EdgeS002G020082P05LogP1 * (q11EdgeS002G020082P05LogY ^ 2)) = q11EdgeS002G020082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 1 q11EdgeS002G020082P05LogP1 q11EdgeS002G020082P05LogP2 q11EdgeS002G020082P05LogP1_exact hBridge19
theorem q11EdgeS002G020082P05LogP3_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P05LogP3 := by
  have hBridge1 : q11EdgeS002G020082P05LogP3 = N3.frac (556023983191822698549492362036702753491464274767811678498928280361) (2842517905394329980483207963584161373297712697255989705440231180466996009) := rfl
  have hBridge2 : q11EdgeS002G020082P05LogP2 = N3.frac (67618004456756451257906384930952636503169841) (2006636954594774489247234945118432624752872659761) := rfl
  have hBridge3 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt4 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge8 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge10 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge9.trans hBridge8
  have hInt11 : (2006636954594774489247234945118432624752872659761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2842517905394329980483207963584161373297712697255989705440231180466996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (67618004456756451257906384930952636503169841 : Int) * (8223016749147264825721 : Int) * (2842517905394329980483207963584161373297712697255989705440231180466996009 : Int) = (556023983191822698549492362036702753491464274767811678498928280361 : Int) * 2006636954594774489247234945118432624752872659761 * 1416558136680162692872569 := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogP2 * (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (556023983191822698549492362036702753491464274767811678498928280361) (2842517905394329980483207963584161373297712697255989705440231180466996009) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2842517905394329980483207963584161373297712697255989705440231180466996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2842517905394329980483207963584161373297712697255989705440231180466996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (556023983191822698549492362036702753491464274767811678498928280361 : Int) * 2842517905394329980483207963584161373297712697255989705440231180466996009 = (556023983191822698549492362036702753491464274767811678498928280361 : Int) * 2842517905394329980483207963584161373297712697255989705440231180466996009 := rfl
  have hBridge19 : (q11EdgeS002G020082P05LogP2 * (q11EdgeS002G020082P05LogY ^ 2)) = q11EdgeS002G020082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 2 q11EdgeS002G020082P05LogP2 q11EdgeS002G020082P05LogP3 q11EdgeS002G020082P05LogP2_exact hBridge19
theorem q11EdgeS002G020082P05LogP4_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P05LogP4 := by
  have hBridge1 : q11EdgeS002G020082P05LogP4 = N3.frac (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281) (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121) := rfl
  have hBridge2 : q11EdgeS002G020082P05LogP3 = N3.frac (556023983191822698549492362036702753491464274767811678498928280361) (2842517905394329980483207963584161373297712697255989705440231180466996009) := rfl
  have hBridge3 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt4 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge8 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge10 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge9.trans hBridge8
  have hInt11 : (2842517905394329980483207963584161373297712697255989705440231180466996009 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (556023983191822698549492362036702753491464274767811678498928280361 : Int) * (8223016749147264825721 : Int) * (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 : Int) = (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281 : Int) * 2842517905394329980483207963584161373297712697255989705440231180466996009 * 1416558136680162692872569 := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogP3 * (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281) (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281 : Int) * 4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 = (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281 : Int) * 4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 := rfl
  have hBridge19 : (q11EdgeS002G020082P05LogP3 * (q11EdgeS002G020082P05LogY ^ 2)) = q11EdgeS002G020082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 3 q11EdgeS002G020082P05LogP3 q11EdgeS002G020082P05LogP4 q11EdgeS002G020082P05LogP3_exact hBridge19
theorem q11EdgeS002G020082P05LogP5_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P05LogP5 := by
  have hBridge1 : q11EdgeS002G020082P05LogP5 = N3.frac (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601) (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849) := rfl
  have hBridge2 : q11EdgeS002G020082P05LogP4 = N3.frac (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281) (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121) := rfl
  have hBridge3 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt4 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge8 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge10 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge9.trans hBridge8
  have hInt11 : (4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4572194526713935304992293701489601406883084627549254829059269872532963922481640891965281 : Int) * (8223016749147264825721 : Int) * (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 : Int) = (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601 : Int) * 4026591867545391055193711259448926820129301529289734382918829782119883842123526127543602468577121 * 1416558136680162692872569 := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogP4 * (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601) (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601 : Int) * 5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 = (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601 : Int) * 5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 := rfl
  have hBridge19 : (q11EdgeS002G020082P05LogP4 * (q11EdgeS002G020082P05LogY ^ 2)) = q11EdgeS002G020082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 4 q11EdgeS002G020082P05LogP4 q11EdgeS002G020082P05LogP5 q11EdgeS002G020082P05LogP4_exact hBridge19
theorem q11EdgeS002G020082P05LogP6_exact : (q11EdgeS002G020082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P05LogP6 := by
  have hBridge1 : q11EdgeS002G020082P05LogP6 = N3.frac (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321) (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081) := rfl
  have hBridge2 : q11EdgeS002G020082P05LogP5 = N3.frac (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601) (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849) := rfl
  have hBridge3 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hInt4 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge8 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge10 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge9.trans hBridge8
  have hInt11 : (5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (37597232173528141374793092184787957731331480926400343149322443283294488413337343516505644589268843095647792601 : Int) * (8223016749147264825721 : Int) * (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 : Int) = (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321 : Int) * 5703901473061595616264736592172673722859584595748851684157434847422873106800554497921069223292880167996309691373601893849 * 1416558136680162692872569 := rfl
  have hBridge15 : (q11EdgeS002G020082P05LogP5 * (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321) (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321 : Int) * 8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 = (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321 : Int) * 8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 := rfl
  have hBridge19 : (q11EdgeS002G020082P05LogP5 * (q11EdgeS002G020082P05LogY ^ 2)) = q11EdgeS002G020082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05LogY ^ 2) 5 q11EdgeS002G020082P05LogP5 q11EdgeS002G020082P05LogP6 q11EdgeS002G020082P05LogP5_exact hBridge19
def q11EdgeS002G020082P05LogPositive : QI := ⟨((929992452625 : Rat) / 1099511627776), ((929992452627 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P05LogPositive_exact : logPos q11EdgeS002G020082P05LogArgument q11EdgeS002G020082P05LogK = q11EdgeS002G020082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS002G020082P05LogArgument q11EdgeS002G020082P05LogK q11EdgeS002G020082P05LogDown q11EdgeS002G020082P05LogUp q11EdgeS002G020082P05LogY q11EdgeS002G020082P05LogH0 q11EdgeS002G020082P05LogP6 q11EdgeS002G020082P05LogPositive
    q11EdgeS002G020082P05LogDown_exact q11EdgeS002G020082P05LogUp_exact q11EdgeS002G020082P05LogY_exact q11EdgeS002G020082P05LogH0_exact q11EdgeS002G020082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05LogDown = N3.frac (640436664949) (549755813888) := rfl
  have hBridge5 : q11EdgeS002G020082P05LogUp = N3.frac (1280873329899) (1099511627776) := rfl
  have hBridge6 : q11EdgeS002G020082P05LogY = N3.frac (90680851061) (1190192478837) := rfl
  have hBridge7 : q11EdgeS002G020082P05LogH0 = N3.frac (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516) (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955) := rfl
  have hBridge8 : q11EdgeS002G020082P05LogP6 = N3.frac (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321) (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (640436664949 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 640436664948 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS002G020082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1190192478837 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1190192478836 rfl
  have hInt15 : (0 : Int) * 1190192478837 ≤ (90680851061 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 90680851061 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS002G020082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (90680851061 : Int) * (733422046413866874320235398895115507748848590664817795332168733841194980780894441252622782230452179669369012773504536828516 : Int) * (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) = (66507335355709691195314871825667893318564730444316097471218773975574352478453046301591900791055071483280863671162771431154448693655476 : Int) * 1190192478837 * 732000689042904770753974529328826461100313356454435966133537472085935382039404493899870550322586288226193077059612243043955 := rfl
  have hBridge21 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0) = N3.frac (66507335355709691195314871825667893318564730444316097471218773975574352478453046301591900791055071483280863671162771431154448693655476) (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (66507335355709691195314871825667893318564730444316097471218773975574352478453046301591900791055071483280863671162771431154448693655476 : Int) * (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) = (133014670711419382390629743651335786637129460888632194942437547951148704956906092603183801582110142966561727342325542862308897387310952 : Int) * 1 * 871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) = N3.frac (133014670711419382390629743651335786637129460888632194942437547951148704956906092603183801582110142966561727342325542862308897387310952) (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9616645781863054126728071251262056787997507153584462736528786095555420366711553526058487833228037843609755157876751734720064921493621810125511415160328521797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (90680851061 : Int) * (309162669884500330791390079214260333501270295451408103076133041281892696011607680590302451115538235476716250368197140459984618290321 : Int) * (9616645781863054126728071251262056787997507153584462736528786095555420366711553526058487833228037843609755157876751734720064921493621810125511415160328521797 : Int) = (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * 1190192478837 * 8079908042487369085159134510161020529481730576361661600178652226540023934765241805418283312401285996977943241888152179415539498412806512421928081 := rfl
  have hBridge31 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) = N3.frac (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581) (9616645781863054126728071251262056787997507153584462736528786095555420366711553526058487833228037843609755157876751734720064921493621810125511415160328521797) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1190192478837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (90680851061 : Int) * (90680851061 : Int) * (1416558136680162692872569 : Int) = (8223016749147264825721 : Int) * 1190192478837 * 1190192478837 := rfl
  have hBridge36 : (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) = N3.frac (8223016749147264825721) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS002G020082P05LogY ^ 2) = (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogY) := pow_two q11EdgeS002G020082P05LogY
  have hBridge38 : (q11EdgeS002G020082P05LogY ^ 2) = N3.frac (8223016749147264825721) (1416558136680162692872569) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1416558136680162692872569 - (8223016749147264825721 : Int) * 1) * (1416558136680162692872569 : Int) = (1408335119931015428046848 : Int) * 1 * 1416558136680162692872569 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2)) = N3.frac (1408335119931015428046848) (1416558136680162692872569) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9616645781863054126728071251262056787997507153584462736528786095555420366711553526058487833228037843609755157876751734720064921493621810125511415160328521797 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1416558136680162692872569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9560821853930097808566864941925813390282456685652206357946445578734004164014365760495220885022898972449711300263813468882559608090016199960668103855071821824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1408335119931015428046848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * 1416558136680162692872569 * (9560821853930097808566864941925813390282456685652206357946445578734004164014365760495220885022898972449711300263813468882559608090016199960668103855071821824 : Int) = (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * 9616645781863054126728071251262056787997507153584462736528786095555420366711553526058487833228037843609755157876751734720064921493621810125511415160328521797 * (1408335119931015428046848 : Int) := rfl
  have hBridge49 : ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))) = N3.frac (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581) (9560821853930097808566864941925813390282456685652206357946445578734004164014365760495220885022898972449711300263813468882559608090016199960668103855071821824) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9560821853930097808566864941925813390282456685652206357946445578734004164014365760495220885022898972449711300263813468882559608090016199960668103855071821824 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * (4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 : Int) = (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * 1 * 9560821853930097808566864941925813390282456685652206357946445578734004164014365760495220885022898972449711300263813468882559608090016199960668103855071821824 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2)))) = N3.frac (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581) (4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS002G020082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS002G020082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS002G020082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS002G020082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1280873329899 : Int) * 549755813888 - (640436664949 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS002G020082P05LogUp - q11EdgeS002G020082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1280873329898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (640436664949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1280873329898 : Int) = (1 : Int) * 1099511627776 * (640436664949 : Int) := rfl
  have hBridge76 : ((q11EdgeS002G020082P05LogUp - q11EdgeS002G020082P05LogDown) / q11EdgeS002G020082P05LogDown) = N3.frac (1) (1280873329898) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((133014670711419382390629743651335786637129460888632194942437547951148704956906092603183801582110142966561727342325542862308897387310952 : Int) * 4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 - (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * 871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335) * (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) = (280993848343416218193776799149750776954539595462603158077834868752185438067618953876175374553140973869548282624686289868928401038350755198840593274254630195259 : Int) * 871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 * 4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) = N3.frac (280993848343416218193776799149750776954539595462603158077834868752185438067618953876175374553140973869548282624686289868928401038350755198840593274254630195259) (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS002G020082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((280993848343416218193776799149750776954539595462603158077834868752185438067618953876175374553140973869548282624686289868928401038350755198840593274254630195259 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120) * (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 : Int) = (148458696878602109607991032103269576517038167252695281596467655059389634512547192976904912516027064131695788059324482813861453750698971748977049189151464841181015547497704779 : Int) * 1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogK : Rat) * L2.lo)) = N3.frac (148458696878602109607991032103269576517038167252695281596467655059389634512547192976904912516027064131695788059324482813861453750698971748977049189151464841181015547497704779) (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((133014670711419382390629743651335786637129460888632194942437547951148704956906092603183801582110142966561727342325542862308897387310952 : Int) * 4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 + (28035134021417484568899276034381333209508880316132603957775356260304276083212344810772877130551356034114852632996871305137962201535535058880581 : Int) * 871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335) * (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) = (280993848343437805246973290612868829397086069089174479915678290857232925091939388168759448058645268984938807168832558305455808629255711429735775636249968242629 : Int) * 871221714602366854150606166531836323617180308235964715977161946461586125433283443006004375561854324372759686137348454766518511798280335 * 4780410926965048904283432470962906695141228342826103178973222789367002082007182880247610442511449486224855650131906734441279804045008099980334051927535910912 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) = N3.frac (280993848343437805246973290612868829397086069089174479915678290857232925091939388168759448058645268984938807168832558305455808629255711429735775636249968242629) (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1280873329898 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((280993848343437805246973290612868829397086069089174479915678290857232925091939388168759448058645268984938807168832558305455808629255711429735775636249968242629 : Int) * 1280873329898 + (1 : Int) * 1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120) * (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) = (280993848344874682855337659745452991449116853122234574065160019333187551361231502855104397646207151375212496492978674874503028921368991042133422044390099120069 : Int) * 1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 * 1280873329898 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogUp - q11EdgeS002G020082P05LogDown) / q11EdgeS002G020082P05LogDown)) = N3.frac (280993848344874682855337659745452991449116853122234574065160019333187551361231502855104397646207151375212496492978674874503028921368991042133422044390099120069) (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS002G020082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((280993848344874682855337659745452991449116853122234574065160019333187551361231502855104397646207151375212496492978674874503028921368991042133422044390099120069 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120) * (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 : Int) = (148458696878741199637078224524475455568506671124703808881562347622731744480495843313440873561734665956891057061157377430729587038922144884358053665192571736942737025959170741 : Int) * 1840458206881543828149121501320719077629372911988049723904690773906295801572765408895330020366908052196569425300784092759892724557328118492428609992101325701120 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogUp - q11EdgeS002G020082P05LogDown) / q11EdgeS002G020082P05LogDown)) + ((q11EdgeS002G020082P05LogK : Rat) * L2.hi)) = N3.frac (148458696878741199637078224524475455568506671124703808881562347622731744480495843313440873561734665956891057061157377430729587038922144884358053665192571736942737025959170741) (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (929992452625 : Int) * 175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 ≤ (148458696878602109607991032103269576517038167252695281596467655059389634512547192976904912516027064131695788059324482813861453750698971748977049189151464841181015547497704779 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 87834482016466663938499039781531448837045329404471385933892302969239430773784030254677484798265073435770043736892976705340593618992667090655656535627722897965225182184341504 rfl
  have hInt114 : (148458696878602109607991032103269576517038167252695281596467655059389634512547192976904912516027064131695788059324482813861453750698971748977049189151464841181015547497704779 : Int) * 1099511627776 < ((929992452625 : Int)+1) * 175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 87685290215736231049477177614319598452743194459135040677501699364048361582017114239887527214875419212981160305616492590150884781936604463569178859431989102034774817815658495 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogK : Rat) * L2.lo))) = N3.frac (929992452625) 1099511627776 := root129_rdn_cert (929992452625 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((929992452627 : Int)-1) * 175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 < (148458696878741199637078224524475455568506671124703808881562347622731744480495843313440873561734665956891057061157377430729587038922144884358053665192571736942737025959170741 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65245814073333895424329519086793977054711403327840401941063618261567357524887620286604893342843410046499527428932606286641580064705244938330256388356749113072989152022102015 rfl
  have hInt118 : (148458696878741199637078224524475455568506671124703808881562347622731744480495843313440873561734665956891057061157377430729587038922144884358053665192571736942737025959170741 : Int) * 1099511627776 ≤ (929992452627 : Int) * 175519772232202894987976217395851047289788523863606426611394002333287792355801144494565012013140492648751204042509469295491478400929271554224835395059712000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 110273958158868999563646698309057070235077120535766024670330384071720434830913524207960118670297082602251676613576863008849898336224026615894579006702962886927010847977897984 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogUp - q11EdgeS002G020082P05LogDown) / q11EdgeS002G020082P05LogDown)) + ((q11EdgeS002G020082P05LogK : Rat) * L2.hi))) = N3.frac (929992452627) 1099511627776 := root129_rup_cert (929992452627 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS002G020082P05LogPositive.lo = N3.frac (929992452625) (1099511627776) := rfl
  have hBridge121 : q11EdgeS002G020082P05LogPositive.hi = N3.frac (929992452627) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (929992452625 : Int) * 1099511627776 = (929992452625 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) - ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogK : Rat) * L2.lo))) = q11EdgeS002G020082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (929992452627 : Int) * 1099511627776 = (929992452627 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogH0)) + ((2 : Rat) * ((q11EdgeS002G020082P05LogY * q11EdgeS002G020082P05LogP6) / ((1 : Rat) - (q11EdgeS002G020082P05LogY ^ 2))))) + ((q11EdgeS002G020082P05LogUp - q11EdgeS002G020082P05LogDown) / q11EdgeS002G020082P05LogDown)) + ((q11EdgeS002G020082P05LogK : Rat) * L2.hi))) = q11EdgeS002G020082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS002G020082P05LogValue : QI := ⟨((929992452625 : Rat) / 1099511627776), ((929992452627 : Rat) / 1099511627776)⟩
theorem q11EdgeS002G020082P05LogValue_exact : logI q11EdgeS002G020082P05LogArgument = q11EdgeS002G020082P05LogValue := by
  refine q11LogI082_exact q11EdgeS002G020082P05LogArgument q11EdgeS002G020082P05LogK q11EdgeS002G020082P05LogPositive q11EdgeS002G020082P05LogValue q11EdgeS002G020082P05LogK_exact q11EdgeS002G020082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05LogArgument = N3.frac (921005906937880992752777934350871486273449) (395299316603269367977557564922737006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (395299316603269367977557564922737006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 395299316603269367977557564922737006249999 rfl
  have hInt7 : (0 : Int) * 395299316603269367977557564922737006250000 < (921005906937880992752777934350871486273449 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 921005906937880992752777934350871486273448 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS002G020082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P05LogPositive.lo = N3.frac (929992452625) (1099511627776) := rfl
  have hBridge10 : q11EdgeS002G020082P05LogPositive.hi = N3.frac (929992452627) (1099511627776) := rfl
  have hBridge11 : q11EdgeS002G020082P05LogValue.lo = N3.frac (929992452625) (1099511627776) := rfl
  have hBridge12 : q11EdgeS002G020082P05LogValue.hi = N3.frac (929992452627) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (929992452625 : Int) * 1099511627776 = (929992452625 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS002G020082P05LogPositive.lo = q11EdgeS002G020082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (929992452627 : Int) * 1099511627776 = (929992452627 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS002G020082P05LogPositive.hi = q11EdgeS002G020082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS002G020082P05AtanMagnitude : Rat := ((953302713101090666893 : Rat) / 110543403837500000000)
def q11EdgeS002G020082P05AtanReduced : Rat := ((110543403837500000000 : Rat) / 953302713101090666893)
def q11EdgeS002G020082P05AtanRatio : Rat := ((110543403837500000000 : Rat) / 953302713101090666893)
def q11EdgeS002G020082P05AtanDown : Rat := ((127497547445 : Rat) / 1099511627776)
def q11EdgeS002G020082P05AtanUp : Rat := ((63748773723 : Rat) / 549755813888)
def q11EdgeS002G020082P05AtanIndex : Nat := 0
theorem q11EdgeS002G020082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS002G020082P05AtanArgument = q11EdgeS002G020082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS002G020082P05AtanArgument = N3.frac (953302713101090666893) (110543403837500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt5 : (0 : Int) * 110543403837500000000 ≤ (953302713101090666893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953302713101090666893 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS002G020082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS002G020082P05AtanMagnitude = N3.frac (953302713101090666893) (110543403837500000000) := rfl
  have hInt8 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (953302713101090666893 : Int) * 110543403837500000000 = (953302713101090666893 : Int) * 110543403837500000000 := rfl
  have hBridge11 : q11EdgeS002G020082P05AtanArgument = q11EdgeS002G020082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS002G020082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS002G020082P05AtanMagnitude = q11EdgeS002G020082P05AtanReduced := by
  have hBridge1 : q11EdgeS002G020082P05AtanMagnitude = N3.frac (953302713101090666893) (110543403837500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt5 : (1 : Int) * 110543403837500000000 < (953302713101090666893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842759309263590666892 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS002G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (110543403837500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 110543403837500000000 * (953302713101090666893 : Int) = (110543403837500000000 : Int) * 1 * (953302713101090666893 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS002G020082P05AtanMagnitude) = N3.frac (110543403837500000000) (953302713101090666893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS002G020082P05AtanReduced = N3.frac (110543403837500000000) (953302713101090666893) := rfl
  have hInt14 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (110543403837500000000 : Int) * 953302713101090666893 = (110543403837500000000 : Int) * 953302713101090666893 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS002G020082P05AtanMagnitude) = q11EdgeS002G020082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS002G020082P05AtanIndex_exact : atIdx q11EdgeS002G020082P05AtanReduced = q11EdgeS002G020082P05AtanIndex := by
  have hBridge1 : q11EdgeS002G020082P05AtanReduced = N3.frac (110543403837500000000) (953302713101090666893) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (953302713101090666893 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 953302713101090666892 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (110543403837500000000 : Int) * 8 < (1 : Int) * 953302713101090666893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68955482401090666892 rfl
  have hBridge13 : q11EdgeS002G020082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS002G020082P05AtanIndex]
theorem q11EdgeS002G020082P05AtanRatio_exact : (q11EdgeS002G020082P05AtanReduced - (q11EdgeS002G020082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS002G020082P05AtanReduced * ((q11EdgeS002G020082P05AtanIndex : Rat) / 4)) = q11EdgeS002G020082P05AtanRatio := by
  have hBridge1 : q11EdgeS002G020082P05AtanReduced = N3.frac (110543403837500000000) (953302713101090666893) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS002G020082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS002G020082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS002G020082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((110543403837500000000 : Int) * 1 - (0 : Int) * 953302713101090666893) * (953302713101090666893 : Int) = (110543403837500000000 : Int) * 953302713101090666893 * 1 := rfl
  have hBridge16 : (q11EdgeS002G020082P05AtanReduced - ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (110543403837500000000) (953302713101090666893) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (110543403837500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 953302713101090666893 * 1 := rfl
  have hBridge22 : (q11EdgeS002G020082P05AtanReduced * ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS002G020082P05AtanReduced * ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (110543403837500000000 : Int) * 1 * (953302713101090666893 : Int) = (110543403837500000000 : Int) * 953302713101090666893 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P05AtanReduced - ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P05AtanReduced * ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (110543403837500000000) (953302713101090666893) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS002G020082P05AtanRatio = N3.frac (110543403837500000000) (953302713101090666893) := rfl
  have hInt35 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (953302713101090666893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (110543403837500000000 : Int) * 953302713101090666893 = (110543403837500000000 : Int) * 953302713101090666893 := rfl
  have hBridge38 : ((q11EdgeS002G020082P05AtanReduced - ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS002G020082P05AtanReduced * ((q11EdgeS002G020082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS002G020082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS002G020082P05AtanDown_exact : rdn q11EdgeS002G020082P05AtanRatio = q11EdgeS002G020082P05AtanDown := by
  have hBridge1 : q11EdgeS002G020082P05AtanRatio = N3.frac (110543403837500000000) (953302713101090666893) := rfl
  have hInt2 : 0 < (953302713101090666893 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (127497547445 : Int) * 953302713101090666893 ≤ (110543403837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 215819606963041761615 rfl
  have hInt4 : (110543403837500000000 : Int) * 1099511627776 < ((127497547445 : Int)+1) * 953302713101090666893 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 737483106138048905277 rfl
  have hBridge5 : (rdn q11EdgeS002G020082P05AtanRatio) = N3.frac (127497547445) 1099511627776 := root129_rdn_cert (127497547445 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127497547445 : Int) * 1099511627776 = (127497547445 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS002G020082P05AtanRatio) = q11EdgeS002G020082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS002G020082P05AtanUp_exact : rup q11EdgeS002G020082P05AtanRatio = q11EdgeS002G020082P05AtanUp := by
  have hBridge1 : q11EdgeS002G020082P05AtanRatio = N3.frac (110543403837500000000) (953302713101090666893) := rfl
  have hInt2 : 0 < (953302713101090666893 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((127497547446 : Int)-1) * 953302713101090666893 < (110543403837500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 215819606963041761614 rfl
  have hInt4 : (110543403837500000000 : Int) * 1099511627776 ≤ (127497547446 : Int) * 953302713101090666893 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 737483106138048905278 rfl
  have hBridge5 : (rup q11EdgeS002G020082P05AtanRatio) = N3.frac (127497547446) 1099511627776 := root129_rup_cert (127497547446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS002G020082P05AtanUp = N3.frac (63748773723) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (127497547446 : Int) * 549755813888 = (63748773723 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS002G020082P05AtanRatio) = q11EdgeS002G020082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS002G020082P05AtanH0 : Rat := ((1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS002G020082P05AtanH1 : Rat := ((489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791 : Rat) / (693 * 2 ^ 320))
def q11EdgeS002G020082P05AtanH2 : Rat := ((1212786629346105544476247815115505376863849820316645377752467223963383994893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS002G020082P05AtanH3 : Rat := ((143192117540658686854142653164462994637224525149199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS002G020082P05AtanH4 : Rat := ((13151883394320510687515711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS002G020082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS002G020082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS002G020082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS002G020082P05AtanP1 : Rat := ((16255624604490026028025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS002G020082P05AtanP2 : Rat := ((264245331282101515131767292562341958085400625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS002G020082P05AtanP3 : Rat := ((4295472908810947344313953189213726498587507687359367402009602515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS002G020082P05AtanP4 : Rat := ((69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS002G020082P05AtanP5 : Rat := ((1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS002G020082P05AtanP6 : Rat := ((18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS002G020082P05AtanH6_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 6 0 = q11EdgeS002G020082P05AtanH6 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS002G020082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS002G020082P05AtanH5_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 5 1 = q11EdgeS002G020082P05AtanH5 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-16255624604490026028025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH6)) = q11EdgeS002G020082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P05AtanDown ^ 2) 5 0 q11EdgeS002G020082P05AtanH6 q11EdgeS002G020082P05AtanH5 q11EdgeS002G020082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8ae08eb382d7d865 : q11EdgeS002G020082P05AtanH4 = N3.frac (13151883394320510687515711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanH4_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 4 2 = q11EdgeS002G020082P05AtanH4 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH4 = N3.frac (13151883394320510687515711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ae08eb382d7d865
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-16255624604490026028025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-16255624604490026028025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH5) = N3.frac (-16255624604490026028025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-16255624604490026028025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13151883394320510687515711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH5)) = N3.frac (13151883394320510687515711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13151883394320510687515711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13151883394320510687515711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH5)) = q11EdgeS002G020082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P05AtanDown ^ 2) 4 1 q11EdgeS002G020082P05AtanH5 q11EdgeS002G020082P05AtanH4 q11EdgeS002G020082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_8edc88521703a873 : q11EdgeS002G020082P05AtanH3 = N3.frac (143192117540658686854142653164462994637224525149199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanH3_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 3 3 = q11EdgeS002G020082P05AtanH3 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH3 = N3.frac (143192117540658686854142653164462994637224525149199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8edc88521703a873
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P05AtanH4 = N3.frac (13151883394320510687515711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8ae08eb382d7d865
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-16255624604490026028025 : Int) * (13151883394320510687515711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-213792079300100292574592182064146329816113800775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH4) = N3.frac (-213792079300100292574592182064146329816113800775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-213792079300100292574592182064146329816113800775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143192117540658686854142653164462994637224525149199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH4)) = N3.frac (143192117540658686854142653164462994637224525149199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143192117540658686854142653164462994637224525149199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143192117540658686854142653164462994637224525149199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH4)) = q11EdgeS002G020082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P05AtanDown ^ 2) 3 2 q11EdgeS002G020082P05AtanH4 q11EdgeS002G020082P05AtanH3 q11EdgeS002G020082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6624a886b6d6a067 : q11EdgeS002G020082P05AtanH2 = N3.frac (1212786629346105544476247815115505376863849820316645377752467223963383994893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanH2_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 2 4 = q11EdgeS002G020082P05AtanH2 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH2 = N3.frac (1212786629346105544476247815115505376863849820316645377752467223963383994893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6624a886b6d6a067
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P05AtanH3 = N3.frac (143192117540658686854142653164462994637224525149199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8edc88521703a873
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16255624604490026028025 : Int) * (143192117540658686854142653164462994637224525149199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2327677309062959184995470579867430920919304043631712045161174706480301975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH3) = N3.frac (-2327677309062959184995470579867430920919304043631712045161174706480301975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2327677309062959184995470579867430920919304043631712045161174706480301975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212786629346105544476247815115505376863849820316645377752467223963383994893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH3)) = N3.frac (1212786629346105544476247815115505376863849820316645377752467223963383994893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212786629346105544476247815115505376863849820316645377752467223963383994893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212786629346105544476247815115505376863849820316645377752467223963383994893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH3)) = q11EdgeS002G020082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P05AtanDown ^ 2) 2 3 q11EdgeS002G020082P05AtanH3 q11EdgeS002G020082P05AtanH2 q11EdgeS002G020082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_30f89f10dcc934e8 : q11EdgeS002G020082P05AtanH1 = N3.frac (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanH1_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 1 5 = q11EdgeS002G020082P05AtanH1 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH1 = N3.frac (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30f89f10dcc934e8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P05AtanH2 = N3.frac (1212786629346105544476247815115505376863849820316645377752467223963383994893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6624a886b6d6a067
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16255624604490026028025 : Int) * (1212786629346105544476247815115505376863849820316645377752467223963383994893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-3942920834399015747037842055990995600367785030743072546399151221963056095577047260885454734975265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH2) = N3.frac (-3942920834399015747037842055990995600367785030743072546399151221963056095577047260885454734975265) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-3942920834399015747037842055990995600367785030743072546399151221963056095577047260885454734975265 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH2)) = N3.frac (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH2)) = q11EdgeS002G020082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P05AtanDown ^ 2) 1 4 q11EdgeS002G020082P05AtanH2 q11EdgeS002G020082P05AtanH1 q11EdgeS002G020082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4c24a0571ac02d83 : q11EdgeS002G020082P05AtanH0 = N3.frac (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanH0_exact : hsum (-q11EdgeS002G020082P05AtanDown ^ 2) 0 6 = q11EdgeS002G020082P05AtanH0 := by
  have hBridge1 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge8 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (-16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS002G020082P05AtanH0 = N3.frac (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c24a0571ac02d83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS002G020082P05AtanH1 = N3.frac (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_30f89f10dcc934e8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-16255624604490026028025 : Int) * (489470084463331213286212172069175542872856959633643717311367460184969700559750919794418787347373791 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-7956641948163938087823149736458618202895536373603752830809937804619869184109272658092053023894012679691624468718716492775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH1) = N3.frac (-7956641948163938087823149736458618202895536373603752830809937804619869184109272658092053023894012679691624468718716492775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-7956641948163938087823149736458618202895536373603752830809937804619869184109272658092053023894012679691624468718716492775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH1)) = N3.frac (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS002G020082P05AtanDown ^ 2)) * q11EdgeS002G020082P05AtanH1)) = q11EdgeS002G020082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS002G020082P05AtanDown ^ 2) 0 5 q11EdgeS002G020082P05AtanH1 q11EdgeS002G020082P05AtanH0 q11EdgeS002G020082P05AtanH1_exact hBridge33
theorem q11EdgeS002G020082P05AtanP0_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS002G020082P05AtanP0 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS002G020082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_206c2d92df8eb18c : q11EdgeS002G020082P05AtanP1 = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanP1_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS002G020082P05AtanP1 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP1 = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_206c2d92df8eb18c
  have hBridge2 : q11EdgeS002G020082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge10 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (16255624604490026028025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05AtanP0 * (q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16255624604490026028025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (16255624604490026028025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P05AtanP0 * (q11EdgeS002G020082P05AtanDown ^ 2)) = q11EdgeS002G020082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05AtanDown ^ 2) 0 q11EdgeS002G020082P05AtanP0 q11EdgeS002G020082P05AtanP1 q11EdgeS002G020082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_8ddcabd41a206b30 : q11EdgeS002G020082P05AtanP2 = N3.frac (264245331282101515131767292562341958085400625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanP2_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS002G020082P05AtanP2 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP2 = N3.frac (264245331282101515131767292562341958085400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ddcabd41a206b30
  have hBridge2 : q11EdgeS002G020082P05AtanP1 = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_206c2d92df8eb18c
  have hBridge3 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge10 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (16255624604490026028025 : Int) * (16255624604490026028025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (264245331282101515131767292562341958085400625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05AtanP1 * (q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (264245331282101515131767292562341958085400625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (264245331282101515131767292562341958085400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (264245331282101515131767292562341958085400625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P05AtanP1 * (q11EdgeS002G020082P05AtanDown ^ 2)) = q11EdgeS002G020082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05AtanDown ^ 2) 1 q11EdgeS002G020082P05AtanP1 q11EdgeS002G020082P05AtanP2 q11EdgeS002G020082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_07e7db58381d8456 : q11EdgeS002G020082P05AtanP3 = N3.frac (4295472908810947344313953189213726498587507687359367402009602515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanP3_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS002G020082P05AtanP3 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP3 = N3.frac (4295472908810947344313953189213726498587507687359367402009602515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07e7db58381d8456
  have hBridge2 : q11EdgeS002G020082P05AtanP2 = N3.frac (264245331282101515131767292562341958085400625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_8ddcabd41a206b30
  have hBridge3 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge10 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (264245331282101515131767292562341958085400625 : Int) * (16255624604490026028025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (4295472908810947344313953189213726498587507687359367402009602515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05AtanP2 * (q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (4295472908810947344313953189213726498587507687359367402009602515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4295472908810947344313953189213726498587507687359367402009602515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (4295472908810947344313953189213726498587507687359367402009602515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P05AtanP2 * (q11EdgeS002G020082P05AtanDown ^ 2)) = q11EdgeS002G020082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05AtanDown ^ 2) 2 q11EdgeS002G020082P05AtanP2 q11EdgeS002G020082P05AtanP3 q11EdgeS002G020082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_47be5865a7ee2bf2 : q11EdgeS002G020082P05AtanP4 = N3.frac (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanP4_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS002G020082P05AtanP4 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP4 = N3.frac (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47be5865a7ee2bf2
  have hBridge2 : q11EdgeS002G020082P05AtanP3 = N3.frac (4295472908810947344313953189213726498587507687359367402009602515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_07e7db58381d8456
  have hBridge3 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge10 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4295472908810947344313953189213726498587507687359367402009602515625 : Int) * (16255624604490026028025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05AtanP3 * (q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P05AtanP3 * (q11EdgeS002G020082P05AtanDown ^ 2)) = q11EdgeS002G020082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05AtanDown ^ 2) 3 q11EdgeS002G020082P05AtanP3 q11EdgeS002G020082P05AtanP4 q11EdgeS002G020082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_370c018e3b91081b : q11EdgeS002G020082P05AtanP5 = N3.frac (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanP5_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS002G020082P05AtanP5 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP5 = N3.frac (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_370c018e3b91081b
  have hBridge2 : q11EdgeS002G020082P05AtanP4 = N3.frac (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_47be5865a7ee2bf2
  have hBridge3 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge10 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (69825595104387577562771978515858508434862044878589599694903718006037473361140766750390625 : Int) * (16255624604490026028025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05AtanP4 * (q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P05AtanP4 * (q11EdgeS002G020082P05AtanDown ^ 2)) = q11EdgeS002G020082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05AtanDown ^ 2) 4 q11EdgeS002G020082P05AtanP4 q11EdgeS002G020082P05AtanP5 q11EdgeS002G020082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fe7a70b7ee25a067 : q11EdgeS002G020082P05AtanP6 = N3.frac (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanP6_exact : (q11EdgeS002G020082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS002G020082P05AtanP6 := by
  have hBridge1 : q11EdgeS002G020082P05AtanP6 = N3.frac (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe7a70b7ee25a067
  have hBridge2 : q11EdgeS002G020082P05AtanP5 = N3.frac (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_370c018e3b91081b
  have hBridge3 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (127497547445 : Int) * (127497547445 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (16255624604490026028025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS002G020082P05AtanDown ^ 2) = (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanDown) := pow_two q11EdgeS002G020082P05AtanDown
  have hBridge10 : (q11EdgeS002G020082P05AtanDown ^ 2) = N3.frac (16255624604490026028025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1135058661802041013204839458287385736637381767435389696909672326732588993284657641535541526674534404585947265625 : Int) * (16255624604490026028025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS002G020082P05AtanP5 * (q11EdgeS002G020082P05AtanDown ^ 2)) = N3.frac (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS002G020082P05AtanP5 * (q11EdgeS002G020082P05AtanDown ^ 2)) = q11EdgeS002G020082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS002G020082P05AtanDown ^ 2) 5 q11EdgeS002G020082P05AtanP5 q11EdgeS002G020082P05AtanP6 q11EdgeS002G020082P05AtanP5_exact hBridge19
def q11EdgeS002G020082P05AtanSeries : QI := ⟨((3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Rat) / (9009 * 2 ^ 520)), ((3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G020082P05AtanShifted : QI := ⟨((3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Rat) / (9009 * 2 ^ 520)), ((3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS002G020082P05AtanPositive : QI := ⟨((4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS002G020082P05AtanValue : QI := ⟨((800089085247 : Rat) / 549755813888), ((12501391957 : Rat) / 8589934592)⟩
private theorem root158SharedFracBridge_e2e0463758fc5a29 : q11EdgeS002G020082P05AtanSeries.lo = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_44f5eb2d9b428d09 : q11EdgeS002G020082P05AtanSeries.hi = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanSeries_exact : atser q11EdgeS002G020082P05AtanRatio = q11EdgeS002G020082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS002G020082P05AtanRatio q11EdgeS002G020082P05AtanDown q11EdgeS002G020082P05AtanUp q11EdgeS002G020082P05AtanH0 q11EdgeS002G020082P05AtanP6 q11EdgeS002G020082P05AtanSeries
    q11EdgeS002G020082P05AtanDown_exact q11EdgeS002G020082P05AtanUp_exact q11EdgeS002G020082P05AtanH0_exact q11EdgeS002G020082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05AtanDown = N3.frac (127497547445) (1099511627776) := rfl
  have hBridge5 : q11EdgeS002G020082P05AtanUp = N3.frac (63748773723) (549755813888) := rfl
  have hBridge6 : q11EdgeS002G020082P05AtanH0 = N3.frac (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_4c24a0571ac02d83
  have hBridge7 : q11EdgeS002G020082P05AtanP6 = N3.frac (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fe7a70b7ee25a067
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (127497547445 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 127497547445 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS002G020082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (127497547445 : Int) * (1781542523566063714543728836461628610707590578057048141560836996278048932873561675220252176799241504505389273708395296416793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (227142302423649239036932003853981139715660464747463471345301891286871832231078549872527782736325821960689050182830220399714904012243885 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanH0) = N3.frac (227142302423649239036932003853981139715660464747463471345301891286871832231078549872527782736325821960689050182830220399714904012243885) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (127497547445 : Int) * (18451087510328781159287903136545373338773647586349181644644890544006855915330702144165875363727909443615581484935733520806328369140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) = N3.frac (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) / (13 : Rat)) = N3.frac (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((227142302423649239036932003853981139715660464747463471345301891286871832231078549872527782736325821960689050182830220399714904012243885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanH0) - ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) / (13 : Rat))) = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((227142302423649239036932003853981139715660464747463471345301891286871832231078549872527782736325821960689050182830220399714904012243885 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2352468405259990703405331532566258050655531191256264521075035062311345972470155099490951924136855766358041152716857237344881745900756309814453125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3569776523648263913567298736988941844027138335440678682825134033195425767081376409515516817019402921014991916628318669106796296788613679291487439860768676554505 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanH0) + ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) / (13 : Rat))) = N3.frac (3569776523648263913567298736988941844027138335440678682825134033195425767081376409515516817019402921014991916628318669106796296788613679291487439860768676554505) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((63748773723 : Int) * 1099511627776 - (127497547445 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS002G020082P05AtanUp - q11EdgeS002G020082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((3569776523648263913567298736988941844027138335440678682825134033195425767081376409515516817019402921014991916628318669106796296788613679291487439860768676554505 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanH0) + ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P05AtanUp - q11EdgeS002G020082P05AtanDown)) = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS002G020082P05AtanSeries.lo = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e0463758fc5a29
  have hBridge52 : q11EdgeS002G020082P05AtanSeries.hi = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44f5eb2d9b428d09
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanH0) - ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) / (13 : Rat))) = q11EdgeS002G020082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanH0) + ((q11EdgeS002G020082P05AtanDown * q11EdgeS002G020082P05AtanP6) / (13 : Rat))) + (q11EdgeS002G020082P05AtanUp - q11EdgeS002G020082P05AtanDown)) = q11EdgeS002G020082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5f9ef4569a6d68d8 : q11EdgeS002G020082P05AtanShifted.lo = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0c10612cc0fc4cf3 : q11EdgeS002G020082P05AtanShifted.hi = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanShifted_exact : atanS q11EdgeS002G020082P05AtanReduced = q11EdgeS002G020082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS002G020082P05AtanReduced q11EdgeS002G020082P05AtanRatio q11EdgeS002G020082P05AtanIndex q11EdgeS002G020082P05AtanSeries q11EdgeS002G020082P05AtanShifted
    q11EdgeS002G020082P05AtanIndex_exact q11EdgeS002G020082P05AtanRatio_exact q11EdgeS002G020082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05AtanSeries.lo = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e2e0463758fc5a29
  have hBridge5 : q11EdgeS002G020082P05AtanSeries.hi = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_44f5eb2d9b428d09
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS002G020082P05AtanSeries.lo) = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS002G020082P05AtanSeries.hi) = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS002G020082P05AtanShifted.lo = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f9ef4569a6d68d8
  have hBridge17 : q11EdgeS002G020082P05AtanShifted.hi = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c10612cc0fc4cf3
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS002G020082P05AtanSeries.lo) = q11EdgeS002G020082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS002G020082P05AtanSeries.hi) = q11EdgeS002G020082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS002G020082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_161722d456b5516d : q11EdgeS002G020082P05AtanPositive.lo = N3.frac (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86061dd289be7933 : q11EdgeS002G020082P05AtanPositive.hi = N3.frac (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS002G020082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS002G020082P05AtanPositive_exact : atanP q11EdgeS002G020082P05AtanMagnitude = q11EdgeS002G020082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS002G020082P05AtanMagnitude q11EdgeS002G020082P05AtanReduced q11EdgeS002G020082P05AtanShifted q11EdgeS002G020082P05AtanPositive
    q11EdgeS002G020082P05AtanReduced_exact q11EdgeS002G020082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05AtanMagnitude = N3.frac (953302713101090666893) (110543403837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt7 : (1 : Int) * 110543403837500000000 < (953302713101090666893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 842759309263590666892 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS002G020082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS002G020082P05AtanShifted.lo = N3.frac (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5f9ef4569a6d68d8
  have hBridge24 : q11EdgeS002G020082P05AtanShifted.hi = N3.frac (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0c10612cc0fc4cf3
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3569776523676387746257095511001458653470344970689167803492402758293515912130641383510544085491066758697490915796497549929269049054278770104382148023093044750089 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P05AtanShifted.hi) = N3.frac (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (3569776523645003392357608389874022054523001501782470116594052850569215768485012883997673182051508461648138234536146424069130732657653673191668991615365844523255 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P05AtanShifted.lo) = N3.frac (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS002G020082P05AtanPositive.lo = N3.frac (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_161722d456b5516d
  have hBridge46 : q11EdgeS002G020082P05AtanPositive.hi = N3.frac (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86061dd289be7933
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS002G020082P05AtanShifted.hi) = q11EdgeS002G020082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS002G020082P05AtanShifted.lo) = q11EdgeS002G020082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS002G020082P05AtanValue_exact : atanI q11EdgeS002G020082P05AtanArgument = q11EdgeS002G020082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS002G020082P05AtanArgument q11EdgeS002G020082P05AtanMagnitude q11EdgeS002G020082P05AtanPositive q11EdgeS002G020082P05AtanValue
    q11EdgeS002G020082P05AtanMagnitude_exact q11EdgeS002G020082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05AtanArgument = N3.frac (953302713101090666893) (110543403837500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (110543403837500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 110543403837499999999 rfl
  have hInt7 : (0 : Int) * 110543403837500000000 ≤ (953302713101090666893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953302713101090666893 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS002G020082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS002G020082P05AtanPositive.lo = N3.frac (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_161722d456b5516d
  have hBridge10 : q11EdgeS002G020082P05AtanPositive.hi = N3.frac (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86061dd289be7933
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1600178170494 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1011608601730901775357162296152920099486622643322012327340818951558223891707129440965447576451759678752433486689573431442978038146406944379571031697017944000112748749737951232 rfl
  have hInt13 : (4291834177098083525793988761221286530616391078368549331782825062146436357307635694185342702383007755303144108123641210815365979252388888668328889998379062899618977202044436807 : Int) * 1099511627776 < ((1600178170494 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1937388996922732435337720301719063976745350175958184741504678241959583045473841865528890449724647376424800327040945436529225788275781206222172638808250894399887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS002G020082P05AtanPositive.lo) = N3.frac (1600178170494) 1099511627776 := root129_rdn_cert (1600178170494 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1600178170496 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1353499046740414067010438101157955114782797424377071078199683279418154686510988084682711328439251350544574980776549082420485871424723170674302290056329029305878453218101428223 rfl
  have hInt17 : (4291834177101076571033828269890923090699115013462811299025476120750846313260157524054839744065025272915914477726526336554903644864603904512469346806703001110783709043340312249 : Int) * 1099511627776 ≤ (1600178170496 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1595498551913220143684444496714028961449175394903125990645813914099652250669983221811626697737155704632658832953969785551717954997464979927441380448939809094121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS002G020082P05AtanPositive.hi) = N3.frac (1600178170496) 1099511627776 := root129_rup_cert (1600178170496 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS002G020082P05AtanValue.lo = N3.frac (800089085247) (549755813888) := rfl
  have hBridge20 : q11EdgeS002G020082P05AtanValue.hi = N3.frac (12501391957) (8589934592) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1600178170494 : Int) * 549755813888 = (800089085247 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS002G020082P05AtanPositive.lo) = q11EdgeS002G020082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1600178170496 : Int) * 8589934592 = (12501391957 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS002G020082P05AtanPositive.hi) = q11EdgeS002G020082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS002G020082P05 : EV := ⟨⟨((-680732980533 : Rat) / 1099511627776), ((-340366490265 : Rat) / 549755813888)⟩, ⟨((929992452625 : Rat) / 2199023255552), ((929992452627 : Rat) / 2199023255552)⟩, ⟨((800089085247 : Rat) / 549755813888), ((12501391957 : Rat) / 8589934592)⟩⟩
theorem q11EdgeS002G020082P05AtU_exact : edge q11EdgeS002G020082P05U q11EdgeS002G020082Y = q11EdgeS002G020082P05 := by
  refine q11Edge082_exact q11EdgeS002G020082P05U q11EdgeS002G020082Y q11EdgeS002G020082P05LogArgument q11EdgeS002G020082P05AtanArgument q11EdgeS002G020082P05LogValue q11EdgeS002G020082P05AtanValue q11EdgeS002G020082P05
    q11EdgeS002G020082P05LogArgument_exact q11EdgeS002G020082P05AtanArgument_exact q11EdgeS002G020082P05LogValue_exact q11EdgeS002G020082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS002G020082P05U = N3.frac (953302713101090666893) (628728332909587722500) := rfl
  have hBridge5 : q11EdgeS002G020082Y = N3.frac (44217361535000000) (251491333163835089) := rfl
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
  have hInt17 : 0 < (628728332909587722500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 628728332909587722499 rfl
  have hInt18 : (0 : Int) * 628728332909587722500 ≤ (953302713101090666893 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 953302713101090666893 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS002G020082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (251491333163835089 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 251491333163835088 rfl
  have hInt22 : (0 : Int) * 251491333163835089 ≤ (44217361535000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44217361535000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS002G020082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS002G020082P05LogValue.lo = N3.frac (929992452625) (1099511627776) := rfl
  have hBridge25 : q11EdgeS002G020082P05LogValue.hi = N3.frac (929992452627) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (929992452625 : Int) * (2199023255552 : Int) = (929992452625 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) = N3.frac (929992452625) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (929992452627 : Int) * (2199023255552 : Int) = (929992452627 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) = N3.frac (929992452627) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS002G020082P05AtanValue.lo = N3.frac (800089085247) (549755813888) := rfl
  have hBridge37 : q11EdgeS002G020082P05AtanValue.hi = N3.frac (12501391957) (8589934592) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((929992452625 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269030802927 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) - (1 : Rat)) = N3.frac (-1269030802927) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (953302713101090666893 : Int) * (-1269030802927 : Int) * (1382588225492623254006079160320000 : Int) = (-1209770507439164611126649686395811 : Int) * 628728332909587722500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1209770507439164611126649686395811) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (44217361535000000 : Int) * (800089085247 : Int) * (2160294102332223834384498688 : Int) = (552778567852719277721015625 : Int) * 251491333163835089 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.lo) = N3.frac (552778567852719277721015625) (2160294102332223834384498688) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2160294102332223834384498688 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1382588225492623254006079160320000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1209770507439164611126649686395811 : Int) * 2160294102332223834384498688 + (552778567852719277721015625 : Int) * 1382588225492623254006079160320000) * (1382588225492623254006079160320000 : Int) = (-855992224013424273385199686395811 : Int) * 1382588225492623254006079160320000 * 2160294102332223834384498688 := rfl
  have hBridge57 : ((q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.lo)) = N3.frac (-855992224013424273385199686395811) (1382588225492623254006079160320000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((929992452627 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1269030802925 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) - (1 : Rat)) = N3.frac (-1269030802925) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (628728332909587722500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (55303529019704930160243166412800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (953302713101090666893 : Int) * (-1269030802925 : Int) * (55303529019704930160243166412800 : Int) = (-48390820297490320228017900202481 : Int) * 628728332909587722500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) - (1 : Rat))) = N3.frac (-48390820297490320228017900202481) (55303529019704930160243166412800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (251491333163835089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (33754595348940997412257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (44217361535000000 : Int) * (12501391957 : Int) * (33754595348940997412257792 : Int) = (8637165122709533968671875 : Int) * 251491333163835089 * 8589934592 := rfl
  have hBridge72 : (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.hi) = N3.frac (8637165122709533968671875) (33754595348940997412257792) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (55303529019704930160243166412800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (33754595348940997412257792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (55303529019704930160243166412800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-48390820297490320228017900202481 : Int) * 33754595348940997412257792 + (8637165122709533968671875 : Int) * 55303529019704930160243166412800) * (55303529019704930160243166412800 : Int) = (-34239688960443019773745900202481 : Int) * 55303529019704930160243166412800 * 33754595348940997412257792 := rfl
  have hBridge77 : ((q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.hi)) = N3.frac (-34239688960443019773745900202481) (55303529019704930160243166412800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1382588225492623254006079160320000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-680732980533 : Int) * 1382588225492623254006079160320000 ≤ (-855992224013424273385199686395811 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 826361398952458249908670812913664 rfl
  have hInt80 : (-855992224013424273385199686395811 : Int) * 1099511627776 < ((-680732980533 : Int)+1) * 1382588225492623254006079160320000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 556226826540165004097408347406335 rfl
  have hBridge81 : (rdn ((q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.lo))) = N3.frac (-680732980533) 1099511627776 := root129_rdn_cert (-680732980533 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (55303529019704930160243166412800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-680732980530 : Int)-1) * 55303529019704930160243166412800 < (-34239688960443019773745900202481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25747792609216151274043205484543 rfl
  have hInt84 : (-34239688960443019773745900202481 : Int) * 1099511627776 ≤ (-680732980530 : Int) * 55303529019704930160243166412800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29555736410488778886199960928256 rfl
  have hBridge85 : (rup ((q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.hi))) = N3.frac (-680732980530) 1099511627776 := root129_rup_cert (-680732980530 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS002G020082P05.g.lo = N3.frac (-680732980533) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-680732980533 : Int) * 1099511627776 = (-680732980533 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.lo))) = q11EdgeS002G020082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS002G020082P05.g.hi = N3.frac (-340366490265) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-680732980530 : Int) * 549755813888 = (-340366490265 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS002G020082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS002G020082Y * q11EdgeS002G020082P05AtanValue.hi))) = q11EdgeS002G020082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS002G020082P05.l.lo = N3.frac (929992452625) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (929992452625 : Int) * 2199023255552 = (929992452625 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.lo) = q11EdgeS002G020082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS002G020082P05.l.hi = N3.frac (929992452627) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (929992452627 : Int) * 2199023255552 = (929992452627 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS002G020082P05LogValue.hi) = q11EdgeS002G020082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS002G020082P05.a.lo = N3.frac (800089085247) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (800089085247 : Int) * 549755813888 = (800089085247 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS002G020082P05AtanValue.lo = q11EdgeS002G020082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS002G020082P05.a.hi = N3.frac (12501391957) (8589934592) := rfl
  have hInt112 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (8589934592 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (12501391957 : Int) * 8589934592 = (12501391957 : Int) * 8589934592 := rfl
  have hBridge115 : q11EdgeS002G020082P05AtanValue.hi = q11EdgeS002G020082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS002G020082P05_exact : edge (q11EdgeS002G020082X - pinnedEdge 5) q11EdgeS002G020082Y = q11EdgeS002G020082P05 := by
  rw [q11EdgeS002G020082P05U_exact]
  exact q11EdgeS002G020082P05AtU_exact

end Li2Lean.P0.Q11Data
end
