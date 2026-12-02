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
def q11EdgeS001G025082P05U : Rat := ((955505122295959738477 : Rat) / 626580060187319802500)
def q11EdgeS001G025082P05LogArgument : Rat := ((918168784751519336310106375187374234279529 : Rat) / 392602571824345306214365008408639006250000)
def q11EdgeS001G025082P05AtanArgument : Rat := ((73500394022766133729 : Rat) / 5535654212500000000)
theorem q11EdgeS001G025082P05U_exact : q11EdgeS001G025082X - pinnedEdge 5 = q11EdgeS001G025082P05U := by
  have hBridge1 : q11EdgeS001G025082X = N3.frac (3007525349919729131329) (1253160120374639605000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1253160120374639605000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007525349919729131329 : Int) * 32 - (28 : Int) * 1253160120374639605000) * (626580060187319802500 : Int) = (955505122295959738477 : Int) * 1253160120374639605000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G025082X - pinnedEdge 5) = N3.frac (955505122295959738477) (626580060187319802500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G025082P05U = N3.frac (955505122295959738477) (626580060187319802500) := rfl
  have hInt9 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (955505122295959738477 : Int) * 626580060187319802500 = (955505122295959738477 : Int) * 626580060187319802500 := rfl
  have hBridge12 : (q11EdgeS001G025082X - pinnedEdge 5) = q11EdgeS001G025082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G025082P05LogArgument_exact : q11EdgeS001G025082P05U ^ 2 + q11EdgeS001G025082Y ^ 2 = q11EdgeS001G025082P05LogArgument := by
  have hBridge1 : q11EdgeS001G025082P05U = N3.frac (955505122295959738477) (626580060187319802500) := rfl
  have hInt2 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (955505122295959738477 : Int) * (955505122295959738477 : Int) * (392602571824345306214365008408639006250000 : Int) = (912990038733816976128700125187374234279529 : Int) * 626580060187319802500 * 626580060187319802500 := rfl
  have hBridge6 : (q11EdgeS001G025082P05U * q11EdgeS001G025082P05U) = N3.frac (912990038733816976128700125187374234279529) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05U ^ 2) = (q11EdgeS001G025082P05U * q11EdgeS001G025082P05U) := pow_two q11EdgeS001G025082P05U
  have hBridge8 : (q11EdgeS001G025082P05U ^ 2) = N3.frac (912990038733816976128700125187374234279529) (392602571824345306214365008408639006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt10 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28785401905000000 : Int) * (28785401905000000 : Int) * (62816411491895248994298401345382241 : Int) = (828599362832377629025000000000000 : Int) * 250632024074927921 * 250632024074927921 := rfl
  have hBridge14 : (q11EdgeS001G025082Y * q11EdgeS001G025082Y) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G025082Y ^ 2) = (q11EdgeS001G025082Y * q11EdgeS001G025082Y) := pow_two q11EdgeS001G025082Y
  have hBridge16 : (q11EdgeS001G025082Y ^ 2) = N3.frac (828599362832377629025000000000000) (62816411491895248994298401345382241) := hBridge15.trans hBridge14
  have hInt17 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62816411491895248994298401345382241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((912990038733816976128700125187374234279529 : Int) * 62816411491895248994298401345382241 + (828599362832377629025000000000000 : Int) * 392602571824345306214365008408639006250000) * (392602571824345306214365008408639006250000 : Int) = (918168784751519336310106375187374234279529 : Int) * 392602571824345306214365008408639006250000 * 62816411491895248994298401345382241 := rfl
  have hBridge21 : ((q11EdgeS001G025082P05U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = N3.frac (918168784751519336310106375187374234279529) (392602571824345306214365008408639006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G025082P05LogArgument = N3.frac (918168784751519336310106375187374234279529) (392602571824345306214365008408639006250000) := rfl
  have hInt23 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (918168784751519336310106375187374234279529 : Int) * 392602571824345306214365008408639006250000 = (918168784751519336310106375187374234279529 : Int) * 392602571824345306214365008408639006250000 := rfl
  have hBridge26 : ((q11EdgeS001G025082P05U ^ 2) + (q11EdgeS001G025082Y ^ 2)) = q11EdgeS001G025082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G025082P05AtanArgument_exact : q11EdgeS001G025082P05U / q11EdgeS001G025082Y = q11EdgeS001G025082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G025082P05U = N3.frac (955505122295959738477) (626580060187319802500) := rfl
  have hBridge2 : q11EdgeS001G025082Y = N3.frac (28785401905000000) (250632024074927921) := rfl
  have hInt3 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5535654212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (28785401905000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (955505122295959738477 : Int) * 250632024074927921 * (5535654212500000000 : Int) = (73500394022766133729 : Int) * 626580060187319802500 * (28785401905000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G025082P05U / q11EdgeS001G025082Y) = N3.frac (73500394022766133729) (5535654212500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G025082P05AtanArgument = N3.frac (73500394022766133729) (5535654212500000000) := rfl
  have hInt10 : (5535654212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5535654212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (73500394022766133729 : Int) * 5535654212500000000 = (73500394022766133729 : Int) * 5535654212500000000 := rfl
  have hBridge13 : (q11EdgeS001G025082P05U / q11EdgeS001G025082Y) = q11EdgeS001G025082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G025082P05LogK : Int := 1
def q11EdgeS001G025082P05LogDown : Rat := ((1285698728875 : Rat) / 1099511627776)
def q11EdgeS001G025082P05LogUp : Rat := ((321424682219 : Rat) / 274877906944)
def q11EdgeS001G025082P05LogY : Rat := ((186187101099 : Rat) / 2385210356651)
theorem q11EdgeS001G025082P05LogK_exact : logRed q11EdgeS001G025082P05LogArgument = q11EdgeS001G025082P05LogK := by
  have hBridge1 : q11EdgeS001G025082P05LogArgument = N3.frac (918168784751519336310106375187374234279529) (392602571824345306214365008408639006250000) := rfl
  have hInt2 : (392602571824345306214365008408639006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-13813327833843002826753308917197617337431 : Int) * 918168784751519336310106375187374234279529 + (32304848059549811385249783905195472092891 : Int) * 392602571824345306214365008408639006250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G025082P05LogArgument.num = (918168784751519336310106375187374234279529 : Int) ∧ q11EdgeS001G025082P05LogArgument.den = (392602571824345306214365008408639006250000 : Nat) := N3.canonical hInt2 (-13813327833843002826753308917197617337431) (32304848059549811385249783905195472092891) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 918168784751519336310106375187374234279529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (918168784751519336310106375187374234279529 : Nat) < 2 ^ (139 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 918168784751519336310106375187374234279529 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 392602571824345306214365008408639006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (392602571824345306214365008408639006250000 : Nat) < 2 ^ (138 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 392602571824345306214365008408639006250000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (785205143648690612428730016817278012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (918168784751519336310106375187374234279529 : Int) * 1 * (785205143648690612428730016817278012500000 : Int) = (918168784751519336310106375187374234279529 : Int) * 392602571824345306214365008408639006250000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G025082P05LogArgument / pow2z (1 : Int)) = N3.frac (918168784751519336310106375187374234279529) (785205143648690612428730016817278012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (785205143648690612428730016817278012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785205143648690612428730016817278012499999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (918168784751519336310106375187374234279529 : Int) * 3 ≤ (4 : Int) * 785205143648690612428730016817278012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 386314220340204440784600941706989347161413 rfl
  have hBridge42 : (q11EdgeS001G025082P05LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (785205143648690612428730016817278012500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 785205143648690612428730016817278012499999 rfl
  have hInt45 : (2 : Int) * 785205143648690612428730016817278012500000 ≤ (918168784751519336310106375187374234279529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1184096066957176784072859091927566677838587 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G025082P05LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G025082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G025082P05LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 918168784751519336310106375187374234279529 : Int) - (Nat.log2 392602571824345306214365008408639006250000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G025082P05LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G025082P05LogDown_exact : rdn (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK) = q11EdgeS001G025082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogArgument = N3.frac (918168784751519336310106375187374234279529) (392602571824345306214365008408639006250000) := rfl
  have hInt10 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785205143648690612428730016817278012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918168784751519336310106375187374234279529 : Int) * 1 * (785205143648690612428730016817278012500000 : Int) = (918168784751519336310106375187374234279529 : Int) * 392602571824345306214365008408639006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK) = N3.frac (918168784751519336310106375187374234279529) (785205143648690612428730016817278012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785205143648690612428730016817278012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1285698728875 : Int) * 785205143648690612428730016817278012500000 ≤ (918168784751519336310106375187374234279529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21493197700782949453107527230148447097504 rfl
  have hInt18 : (918168784751519336310106375187374234279529 : Int) * 1099511627776 < ((1285698728875 : Int)+1) * 785205143648690612428730016817278012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 763711945947907662975622489587129565402495 rfl
  have hBridge19 : (rdn (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK)) = N3.frac (1285698728875) 1099511627776 := root129_rdn_cert (1285698728875 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P05LogDown = N3.frac (1285698728875) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285698728875 : Int) * 1099511627776 = (1285698728875 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK)) = q11EdgeS001G025082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P05LogUp_exact : rup (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK) = q11EdgeS001G025082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G025082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G025082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G025082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogArgument = N3.frac (918168784751519336310106375187374234279529) (392602571824345306214365008408639006250000) := rfl
  have hInt10 : (392602571824345306214365008408639006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (785205143648690612428730016817278012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (918168784751519336310106375187374234279529 : Int) * 1 * (785205143648690612428730016817278012500000 : Int) = (918168784751519336310106375187374234279529 : Int) * 392602571824345306214365008408639006250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK) = N3.frac (918168784751519336310106375187374234279529) (785205143648690612428730016817278012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (785205143648690612428730016817278012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1285698728876 : Int)-1) * 785205143648690612428730016817278012500000 < (918168784751519336310106375187374234279529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21493197700782949453107527230148447097503 rfl
  have hInt18 : (918168784751519336310106375187374234279529 : Int) * 1099511627776 ≤ (1285698728876 : Int) * 785205143648690612428730016817278012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 763711945947907662975622489587129565402496 rfl
  have hBridge19 : (rup (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK)) = N3.frac (1285698728876) 1099511627776 := root129_rup_cert (1285698728876 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G025082P05LogUp = N3.frac (321424682219) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1285698728876 : Int) * 274877906944 = (321424682219 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G025082P05LogArgument / pow2z q11EdgeS001G025082P05LogK)) = q11EdgeS001G025082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G025082P05LogY_exact : logCoordinate q11EdgeS001G025082P05LogDown = q11EdgeS001G025082P05LogY := by
  have hBridge1 : q11EdgeS001G025082P05LogDown = N3.frac (1285698728875) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1285698728875 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (186187101099 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G025082P05LogDown - (1 : Rat)) = N3.frac (186187101099) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1285698728875 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2385210356651 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G025082P05LogDown + (1 : Rat)) = N3.frac (2385210356651) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (186187101099 : Int) * 1099511627776 * (2385210356651 : Int) = (186187101099 : Int) * 1099511627776 * (2385210356651 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G025082P05LogDown - (1 : Rat)) / (q11EdgeS001G025082P05LogDown + (1 : Rat))) = N3.frac (186187101099) (2385210356651) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G025082P05LogDown = ((q11EdgeS001G025082P05LogDown - (1 : Rat)) / (q11EdgeS001G025082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G025082P05LogDown = N3.frac (186187101099) (2385210356651) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt23 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (186187101099 : Int) * 2385210356651 = (186187101099 : Int) * 2385210356651 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G025082P05LogDown = q11EdgeS001G025082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G025082P05LogH0 : Rat := ((2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612 : Rat) / 2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385)
def q11EdgeS001G025082P05LogH1 : Rat := ((404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881 : Rat) / 1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155)
def q11EdgeS001G025082P05LogH2 : Rat := ((14241176889790044900084270147193281478581554478792342202346579757806986939232 : Rat) / 70895855562030707369276371660962975322437641345612025263000689052110640049385)
def q11EdgeS001G025082P05LogH3 : Rat := ((357736268174644801459818185966797544843900304632071 : Rat) / 2492283663469912158669722312597327287357856836393277)
def q11EdgeS001G025082P05LogH4 : Rat := ((62893503629767940042364020 : Rat) / 563233616102043871373644299)
def q11EdgeS001G025082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P05LogP1 : Rat := ((34665636615649247007801 : Rat) / 5689228445475190619935801)
def q11EdgeS001G025082P05LogP2 : Rat := ((1201706361968241779917032594144368551754855601 : Rat) / 32367320304804054008697692371393860874777361511601)
def q11EdgeS001G025082P05LogP3 : Rat := ((41657916062704929972827963158319504849550864942104834421622075543401 : Rat) / 184145079381897941218899666651851883954383484014576688994806984550936727401)
def q11EdgeS001G025082P05LogP4 : Rat := ((1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201 : Rat) / 1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201)
def q11EdgeS001G025082P05LogP5 : Rat := ((50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001 : Rat) / 5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001)
def q11EdgeS001G025082P05LogP6 : Rat := ((1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801 : Rat) / 33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801)
theorem q11EdgeS001G025082P05LogH6_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 6 0 = q11EdgeS001G025082P05LogH6 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G025082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G025082P05LogH5_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 5 1 = q11EdgeS001G025082P05LogH5 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34665636615649247007801 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5689228445475190619935801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH6)) = q11EdgeS001G025082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 5 0 q11EdgeS001G025082P05LogH6 q11EdgeS001G025082P05LogH5 q11EdgeS001G025082P05LogH6_exact hBridge32
theorem q11EdgeS001G025082P05LogH4_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 4 2 = q11EdgeS001G025082P05LogH4 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH4 = N3.frac (62893503629767940042364020) (563233616102043871373644299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (62581512900227096819293811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34665636615649247007801 : Int) * (1 : Int) * (62581512900227096819293811 : Int) = (34665636615649247007801 : Int) * 5689228445475190619935801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH5) = N3.frac (34665636615649247007801) (62581512900227096819293811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (62581512900227096819293811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (563233616102043871373644299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 62581512900227096819293811 + (34665636615649247007801 : Int) * 9) * (563233616102043871373644299 : Int) = (62893503629767940042364020 : Int) * 9 * 62581512900227096819293811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH5)) = N3.frac (62893503629767940042364020) (563233616102043871373644299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (563233616102043871373644299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (563233616102043871373644299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (62893503629767940042364020 : Int) * 563233616102043871373644299 = (62893503629767940042364020 : Int) * 563233616102043871373644299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH5)) = q11EdgeS001G025082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 4 1 q11EdgeS001G025082P05LogH5 q11EdgeS001G025082P05LogH4 q11EdgeS001G025082P05LogH5_exact hBridge32
theorem q11EdgeS001G025082P05LogH3_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 3 3 = q11EdgeS001G025082P05LogH3 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH3 = N3.frac (357736268174644801459818185966797544843900304632071) (2492283663469912158669722312597327287357856836393277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P05LogH4 = N3.frac (62893503629767940042364020) (563233616102043871373644299) := rfl
  have hInt19 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (563233616102043871373644299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (356040523352844594095674616085332469622550976627611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34665636615649247007801 : Int) * (62893503629767940042364020 : Int) * (356040523352844594095674616085332469622550976627611 : Int) = (242249260257172480591938554495010745907046857780 : Int) * 5689228445475190619935801 * 563233616102043871373644299 := rfl
  have hBridge23 : ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH4) = N3.frac (242249260257172480591938554495010745907046857780) (356040523352844594095674616085332469622550976627611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (356040523352844594095674616085332469622550976627611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2492283663469912158669722312597327287357856836393277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 356040523352844594095674616085332469622550976627611 + (242249260257172480591938554495010745907046857780 : Int) * 7) * (2492283663469912158669722312597327287357856836393277 : Int) = (357736268174644801459818185966797544843900304632071 : Int) * 7 * 356040523352844594095674616085332469622550976627611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH4)) = N3.frac (357736268174644801459818185966797544843900304632071) (2492283663469912158669722312597327287357856836393277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2492283663469912158669722312597327287357856836393277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2492283663469912158669722312597327287357856836393277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (357736268174644801459818185966797544843900304632071 : Int) * 2492283663469912158669722312597327287357856836393277 = (357736268174644801459818185966797544843900304632071 : Int) * 2492283663469912158669722312597327287357856836393277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH4)) = q11EdgeS001G025082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 3 2 q11EdgeS001G025082P05LogH4 q11EdgeS001G025082P05LogH3 q11EdgeS001G025082P05LogH4_exact hBridge32
theorem q11EdgeS001G025082P05LogH2_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 2 4 = q11EdgeS001G025082P05LogH2 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH2 = N3.frac (14241176889790044900084270147193281478581554478792342202346579757806986939232) (70895855562030707369276371660962975322437641345612025263000689052110640049385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P05LogH3 = N3.frac (357736268174644801459818185966797544843900304632071) (2492283663469912158669722312597327287357856836393277) := rfl
  have hInt19 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2492283663469912158669722312597327287357856836393277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14179171112406141473855274332192595064487528269122405052600137810422128009877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34665636615649247007801 : Int) * (357736268174644801459818185966797544843900304632071 : Int) * (14179171112406141473855274332192595064487528269122405052600137810422128009877 : Int) = (12401155476780685245799163000137282818805241933987429949288389476971785871 : Int) * 5689228445475190619935801 * 2492283663469912158669722312597327287357856836393277 := rfl
  have hBridge23 : ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH3) = N3.frac (12401155476780685245799163000137282818805241933987429949288389476971785871) (14179171112406141473855274332192595064487528269122405052600137810422128009877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14179171112406141473855274332192595064487528269122405052600137810422128009877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (70895855562030707369276371660962975322437641345612025263000689052110640049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14179171112406141473855274332192595064487528269122405052600137810422128009877 + (12401155476780685245799163000137282818805241933987429949288389476971785871 : Int) * 5) * (70895855562030707369276371660962975322437641345612025263000689052110640049385 : Int) = (14241176889790044900084270147193281478581554478792342202346579757806986939232 : Int) * 5 * 14179171112406141473855274332192595064487528269122405052600137810422128009877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH3)) = N3.frac (14241176889790044900084270147193281478581554478792342202346579757806986939232) (70895855562030707369276371660962975322437641345612025263000689052110640049385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (70895855562030707369276371660962975322437641345612025263000689052110640049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (70895855562030707369276371660962975322437641345612025263000689052110640049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (14241176889790044900084270147193281478581554478792342202346579757806986939232 : Int) * 70895855562030707369276371660962975322437641345612025263000689052110640049385 = (14241176889790044900084270147193281478581554478792342202346579757806986939232 : Int) * 70895855562030707369276371660962975322437641345612025263000689052110640049385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH3)) = q11EdgeS001G025082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 2 3 q11EdgeS001G025082P05LogH3 q11EdgeS001G025082P05LogH2 q11EdgeS001G025082P05LogH3_exact hBridge32
theorem q11EdgeS001G025082P05LogH1_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 1 5 = q11EdgeS001G025082P05LogH1 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH1 = N3.frac (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881) (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P05LogH2 = N3.frac (14241176889790044900084270147193281478581554478792342202346579757806986939232) (70895855562030707369276371660962975322437641345612025263000689052110640049385) := rfl
  have hInt19 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (70895855562030707369276371660962975322437641345612025263000689052110640049385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (403342718129805607884158629982560653914768528138415690709955964637301954737357632873532637788169532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34665636615649247007801 : Int) * (14241176889790044900084270147193281478581554478792342202346579757806986939232 : Int) * (403342718129805607884158629982560653914768528138415690709955964637301954737357632873532637788169532385 : Int) = (493679463040643641634116229998592010311730261042020486146382532459157689931990180719667863416948832 : Int) * 5689228445475190619935801 * 70895855562030707369276371660962975322437641345612025263000689052110640049385 := rfl
  have hBridge23 : ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH2) = N3.frac (493679463040643641634116229998592010311730261042020486146382532459157689931990180719667863416948832) (403342718129805607884158629982560653914768528138415690709955964637301954737357632873532637788169532385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (403342718129805607884158629982560653914768528138415690709955964637301954737357632873532637788169532385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 403342718129805607884158629982560653914768528138415690709955964637301954737357632873532637788169532385 + (493679463040643641634116229998592010311730261042020486146382532459157689931990180719667863416948832 : Int) * 3) * (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 : Int) = (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881 : Int) * 3 * 403342718129805607884158629982560653914768528138415690709955964637301954737357632873532637788169532385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH2)) = N3.frac (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881) (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881 : Int) * 1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 = (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881 : Int) * 1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH2)) = q11EdgeS001G025082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 1 4 q11EdgeS001G025082P05LogH2 q11EdgeS001G025082P05LogH1 q11EdgeS001G025082P05LogH2_exact hBridge32
theorem q11EdgeS001G025082P05LogH0_exact : hsum (q11EdgeS001G025082P05LogY ^ 2) 0 6 = q11EdgeS001G025082P05LogH0 := by
  have hBridge1 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt2 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge6 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge8 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G025082P05LogH0 = N3.frac (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612) (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G025082P05LogH1 = N3.frac (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881) (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155) := rfl
  have hInt19 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34665636615649247007801 : Int) * (404823756518927538809060978672556429945703718921541752168395112234679427807153603415691641378420378881 : Int) * (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) = (4677824412289070014159297342810808805683058413228612362875020725915519625159197432834811500265883789445064039311803327550227 : Int) * 5689228445475190619935801 * 1210028154389416823652475889947681961744305584415247072129867893911905864212072898620597913364508597155 := rfl
  have hBridge23 : ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH1) = N3.frac (4677824412289070014159297342810808805683058413228612362875020725915519625159197432834811500265883789445064039311803327550227) (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 + (4677824412289070014159297342810808805683058413228612362875020725915519625159197432834811500265883789445064039311803327550227 : Int) * 1) * (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) = (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612 : Int) * 1 * 2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH1)) = N3.frac (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612) (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612 : Int) * 2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 = (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612 : Int) * 2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G025082P05LogY ^ 2) * q11EdgeS001G025082P05LogH1)) = q11EdgeS001G025082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 0 5 q11EdgeS001G025082P05LogH1 q11EdgeS001G025082P05LogH0 q11EdgeS001G025082P05LogH1_exact hBridge32
theorem q11EdgeS001G025082P05LogP0_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P05LogP0 := by
  have hBridge1 : q11EdgeS001G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G025082P05LogP1_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P05LogP1 := by
  have hBridge1 : q11EdgeS001G025082P05LogP1 = N3.frac (34665636615649247007801) (5689228445475190619935801) := rfl
  have hBridge2 : q11EdgeS001G025082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt4 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge8 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge10 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (34665636615649247007801 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 1 * 5689228445475190619935801 := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogP0 * (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (34665636615649247007801 : Int) * 5689228445475190619935801 = (34665636615649247007801 : Int) * 5689228445475190619935801 := rfl
  have hBridge19 : (q11EdgeS001G025082P05LogP0 * (q11EdgeS001G025082P05LogY ^ 2)) = q11EdgeS001G025082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 0 q11EdgeS001G025082P05LogP0 q11EdgeS001G025082P05LogP1 q11EdgeS001G025082P05LogP0_exact hBridge19
theorem q11EdgeS001G025082P05LogP2_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P05LogP2 := by
  have hBridge1 : q11EdgeS001G025082P05LogP2 = N3.frac (1201706361968241779917032594144368551754855601) (32367320304804054008697692371393860874777361511601) := rfl
  have hBridge2 : q11EdgeS001G025082P05LogP1 = N3.frac (34665636615649247007801) (5689228445475190619935801) := rfl
  have hBridge3 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt4 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge8 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge10 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge9.trans hBridge8
  have hInt11 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (32367320304804054008697692371393860874777361511601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34665636615649247007801 : Int) * (34665636615649247007801 : Int) * (32367320304804054008697692371393860874777361511601 : Int) = (1201706361968241779917032594144368551754855601 : Int) * 5689228445475190619935801 * 5689228445475190619935801 := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogP1 * (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (1201706361968241779917032594144368551754855601) (32367320304804054008697692371393860874777361511601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (32367320304804054008697692371393860874777361511601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (32367320304804054008697692371393860874777361511601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1201706361968241779917032594144368551754855601 : Int) * 32367320304804054008697692371393860874777361511601 = (1201706361968241779917032594144368551754855601 : Int) * 32367320304804054008697692371393860874777361511601 := rfl
  have hBridge19 : (q11EdgeS001G025082P05LogP1 * (q11EdgeS001G025082P05LogY ^ 2)) = q11EdgeS001G025082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 1 q11EdgeS001G025082P05LogP1 q11EdgeS001G025082P05LogP2 q11EdgeS001G025082P05LogP1_exact hBridge19
theorem q11EdgeS001G025082P05LogP3_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P05LogP3 := by
  have hBridge1 : q11EdgeS001G025082P05LogP3 = N3.frac (41657916062704929972827963158319504849550864942104834421622075543401) (184145079381897941218899666651851883954383484014576688994806984550936727401) := rfl
  have hBridge2 : q11EdgeS001G025082P05LogP2 = N3.frac (1201706361968241779917032594144368551754855601) (32367320304804054008697692371393860874777361511601) := rfl
  have hBridge3 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt4 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge8 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge10 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge9.trans hBridge8
  have hInt11 : (32367320304804054008697692371393860874777361511601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (184145079381897941218899666651851883954383484014576688994806984550936727401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1201706361968241779917032594144368551754855601 : Int) * (34665636615649247007801 : Int) * (184145079381897941218899666651851883954383484014576688994806984550936727401 : Int) = (41657916062704929972827963158319504849550864942104834421622075543401 : Int) * 32367320304804054008697692371393860874777361511601 * 5689228445475190619935801 := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogP2 * (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (41657916062704929972827963158319504849550864942104834421622075543401) (184145079381897941218899666651851883954383484014576688994806984550936727401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (184145079381897941218899666651851883954383484014576688994806984550936727401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (184145079381897941218899666651851883954383484014576688994806984550936727401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (41657916062704929972827963158319504849550864942104834421622075543401 : Int) * 184145079381897941218899666651851883954383484014576688994806984550936727401 = (41657916062704929972827963158319504849550864942104834421622075543401 : Int) * 184145079381897941218899666651851883954383484014576688994806984550936727401 := rfl
  have hBridge19 : (q11EdgeS001G025082P05LogP2 * (q11EdgeS001G025082P05LogY ^ 2)) = q11EdgeS001G025082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 2 q11EdgeS001G025082P05LogP2 q11EdgeS001G025082P05LogP3 q11EdgeS001G025082P05LogP2_exact hBridge19
theorem q11EdgeS001G025082P05LogP4_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P05LogP4 := by
  have hBridge1 : q11EdgeS001G025082P05LogP4 = N3.frac (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201) (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201) := rfl
  have hBridge2 : q11EdgeS001G025082P05LogP3 = N3.frac (41657916062704929972827963158319504849550864942104834421622075543401) (184145079381897941218899666651851883954383484014576688994806984550936727401) := rfl
  have hBridge3 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt4 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge8 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge10 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge9.trans hBridge8
  have hInt11 : (184145079381897941218899666651851883954383484014576688994806984550936727401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (41657916062704929972827963158319504849550864942104834421622075543401 : Int) * (34665636615649247007801 : Int) * (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 : Int) = (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201 : Int) * 184145079381897941218899666651851883954383484014576688994806984550936727401 * 5689228445475190619935801 := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogP3 * (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201) (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201 : Int) * 1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 = (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201 : Int) * 1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 := rfl
  have hBridge19 : (q11EdgeS001G025082P05LogP3 * (q11EdgeS001G025082P05LogY ^ 2)) = q11EdgeS001G025082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 3 q11EdgeS001G025082P05LogP3 q11EdgeS001G025082P05LogP4 q11EdgeS001G025082P05LogP3_exact hBridge19
theorem q11EdgeS001G025082P05LogP5_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P05LogP5 := by
  have hBridge1 : q11EdgeS001G025082P05LogP5 = N3.frac (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001) (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001) := rfl
  have hBridge2 : q11EdgeS001G025082P05LogP4 = N3.frac (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201) (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201) := rfl
  have hBridge3 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt4 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge8 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge10 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge9.trans hBridge8
  have hInt11 : (1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1444098180394946933762012385632141464495940934205056011037107604496712408231015280361071201 : Int) * (34665636615649247007801 : Int) * (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 : Int) = (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001 : Int) * 1047643423713780799699113324630027672505892280879001794051833674382602479837292552918266591657583201 * 5689228445475190619935801 := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogP4 * (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001) (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001 : Int) * 5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 = (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001 : Int) * 5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 := rfl
  have hBridge19 : (q11EdgeS001G025082P05LogP4 * (q11EdgeS001G025082P05LogY ^ 2)) = q11EdgeS001G025082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 4 q11EdgeS001G025082P05LogP4 q11EdgeS001G025082P05LogP5 q11EdgeS001G025082P05LogP4_exact hBridge19
theorem q11EdgeS001G025082P05LogP6_exact : (q11EdgeS001G025082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P05LogP6 := by
  have hBridge1 : q11EdgeS001G025082P05LogP6 = N3.frac (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801) (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801) := rfl
  have hBridge2 : q11EdgeS001G025082P05LogP5 = N3.frac (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001) (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001) := rfl
  have hBridge3 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hInt4 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge8 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge10 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge9.trans hBridge8
  have hInt11 : (5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (50060582758891524010594684268618229358102182137372027302576466725867623248895064145094855720346359211132363439001 : Int) * (34665636615649247007801 : Int) * (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 : Int) = (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801 : Int) * 5960282766907459592129259508357788996178987538470055369982625173662821961108277083395001904091061613493606437066949436079001 * 5689228445475190619935801 := rfl
  have hBridge15 : (q11EdgeS001G025082P05LogP5 * (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801) (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801 : Int) * 33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 = (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801 : Int) * 33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 := rfl
  have hBridge19 : (q11EdgeS001G025082P05LogP5 * (q11EdgeS001G025082P05LogY ^ 2)) = q11EdgeS001G025082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05LogY ^ 2) 5 q11EdgeS001G025082P05LogP5 q11EdgeS001G025082P05LogP6 q11EdgeS001G025082P05LogP5_exact hBridge19
def q11EdgeS001G025082P05LogPositive : QI := ⟨((233531707463 : Rat) / 274877906944), ((467063414927 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P05LogPositive_exact : logPos q11EdgeS001G025082P05LogArgument q11EdgeS001G025082P05LogK = q11EdgeS001G025082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G025082P05LogArgument q11EdgeS001G025082P05LogK q11EdgeS001G025082P05LogDown q11EdgeS001G025082P05LogUp q11EdgeS001G025082P05LogY q11EdgeS001G025082P05LogH0 q11EdgeS001G025082P05LogP6 q11EdgeS001G025082P05LogPositive
    q11EdgeS001G025082P05LogDown_exact q11EdgeS001G025082P05LogUp_exact q11EdgeS001G025082P05LogY_exact q11EdgeS001G025082P05LogH0_exact q11EdgeS001G025082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05LogDown = N3.frac (1285698728875) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P05LogUp = N3.frac (321424682219) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G025082P05LogY = N3.frac (186187101099) (2385210356651) := rfl
  have hBridge7 : q11EdgeS001G025082P05LogH0 = N3.frac (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612) (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385) := rfl
  have hBridge8 : q11EdgeS001G025082P05LogP6 = N3.frac (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801) (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1285698728875 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1285698728874 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G025082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2385210356651 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385210356650 rfl
  have hInt15 : (0 : Int) * 2385210356651 ≤ (186187101099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 186187101099 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G025082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (186187101099 : Int) * (2299386689671661012983924208060559572334593260724199929806185712586101974651845874539910544575324604984483542310087336217965612 : Int) * (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) = (428116142055592488139694648187924915808773118889500678286713002744837925096826763169928394673262108248988276618389874875933967701549407588 : Int) * 2385210356651 * 2294708865259371942969764910717748763528910202310971317443310691860186455026686677107075733075058721195038478270775532890415385 := rfl
  have hBridge21 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0) = N3.frac (428116142055592488139694648187924915808773118889500678286713002744837925096826763169928394673262108248988276618389874875933967701549407588) (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (428116142055592488139694648187924915808773118889500678286713002744837925096826763169928394673262108248988276618389874875933967701549407588 : Int) * (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) = (856232284111184976279389296375849831617546237779001356573426005489675850193653526339856789346524216497976553236779749751867935403098815176 : Int) * 1 * 5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) = N3.frac (856232284111184976279389296375849831617546237779001356573426005489675850193653526339856789346524216497976553236779749751867935403098815176) (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (80881076541428501398230010843990142720902847421379294706462653893266312219373594213323943142398170545612664910411033865285210264145498209909579327780457202991451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (186187101099 : Int) * (1735381970687369415119807386297995932876691663548233284205671948233320896419690387640942605783021745539125255795692386393339649434646801 : Int) * (80881076541428501398230010843990142720902847421379294706462653893266312219373594213323943142398170545612664910411033865285210264145498209909579327780457202991451 : Int) = (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * 2385210356651 * 33909410260565494257229308324592006341931818818910779815242314935489725500910823192917160570893101980964757944729876245458520400769214767323784214801 := rfl
  have hBridge31 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) = N3.frac (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299) (80881076541428501398230010843990142720902847421379294706462653893266312219373594213323943142398170545612664910411033865285210264145498209909579327780457202991451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2385210356651 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (186187101099 : Int) * (186187101099 : Int) * (5689228445475190619935801 : Int) = (34665636615649247007801 : Int) * 2385210356651 * 2385210356651 := rfl
  have hBridge36 : (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) = N3.frac (34665636615649247007801) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G025082P05LogY ^ 2) = (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogY) := pow_two q11EdgeS001G025082P05LogY
  have hBridge38 : (q11EdgeS001G025082P05LogY ^ 2) = N3.frac (34665636615649247007801) (5689228445475190619935801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 5689228445475190619935801 - (34665636615649247007801 : Int) * 1) * (5689228445475190619935801 : Int) = (5654562808859541372928000 : Int) * 1 * 5689228445475190619935801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2)) = N3.frac (5654562808859541372928000) (5689228445475190619935801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (80881076541428501398230010843990142720902847421379294706462653893266312219373594213323943142398170545612664910411033865285210264145498209909579327780457202991451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5689228445475190619935801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (80388251541459021810536648505422291535949340969531879814526417759155038937379734826285367385416084634794977507461279877342377484994417499541808031212270256128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (5654562808859541372928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * 5689228445475190619935801 * (80388251541459021810536648505422291535949340969531879814526417759155038937379734826285367385416084634794977507461279877342377484994417499541808031212270256128000 : Int) = (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * 80881076541428501398230010843990142720902847421379294706462653893266312219373594213323943142398170545612664910411033865285210264145498209909579327780457202991451 * (5654562808859541372928000 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))) = N3.frac (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299) (80388251541459021810536648505422291535949340969531879814526417759155038937379734826285367385416084634794977507461279877342377484994417499541808031212270256128000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (80388251541459021810536648505422291535949340969531879814526417759155038937379734826285367385416084634794977507461279877342377484994417499541808031212270256128000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * (40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 : Int) = (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * 1 * 80388251541459021810536648505422291535949340969531879814526417759155038937379734826285367385416084634794977507461279877342377484994417499541808031212270256128000 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2)))) = N3.frac (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299) (40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G025082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G025082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G025082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G025082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((321424682219 : Int) * 1099511627776 - (1285698728875 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS001G025082P05LogUp - q11EdgeS001G025082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1285698728875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1285698728875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1285698728875 : Int) = (1 : Int) * 1099511627776 * (1285698728875 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G025082P05LogUp - q11EdgeS001G025082P05LogDown) / q11EdgeS001G025082P05LogDown) = N3.frac (1) (1285698728875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((856232284111184976279389296375849831617546237779001356573426005489675850193653526339856789346524216497976553236779749751867935403098815176 : Int) * 40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 - (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * 5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635) * (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) = (44014720267997401684449249805476229789769201272376139053382322419082627667572434225119644364478412067801815523671957915832124951623378248818209144385347101144707 : Int) * 5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 * 40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) = N3.frac (44014720267997401684449249805476229789769201272376139053382322419082627667572434225119644364478412067801815523671957915832124951623378248818209144385347101144707) (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G025082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((44014720267997401684449249805476229789769201272376139053382322419082627667572434225119644364478412067801815523671957915832124951623378248818209144385347101144707 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000) * (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 : Int) = (911856975324128708693961332697934834628704971714788502421726901744311251135033209560417526645509996360615195156856448074854443264464492255893899269893596734378456627850211339 : Int) * 281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogK : Rat) * L2.lo)) = N3.frac (911856975324128708693961332697934834628704971714788502421726901744311251135033209560417526645509996360615195156856448074854443264464492255893899269893596734378456627850211339) (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((856232284111184976279389296375849831617546237779001356573426005489675850193653526339856789346524216497976553236779749751867935403098815176 : Int) * 40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 + (323105738421751103815272077030071916095603408661705403549238242934945612182202201337982681054579971794408566260856814034121301289533802131143934299 : Int) * 5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635) * (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) = (44014720268001925164787154320929643598847622279201477501103586294732317002973523463690195195297143825336579643277079635759776947019855947036262617615183116224893 : Int) * 5473363350915518055711175794802706700652606165003504460489190432806036897021562700825398186203628089334385701687904822555912261355387475635 * 40194125770729510905268324252711145767974670484765939907263208879577519468689867413142683692708042317397488753730639938671188742497208749770904015606135128064000 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) = N3.frac (44014720268001925164787154320929643598847622279201477501103586294732317002973523463690195195297143825336579643277079635759776947019855947036262617615183116224893) (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1285698728875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((44014720268001925164787154320929643598847622279201477501103586294732317002973523463690195195297143825336579643277079635759776947019855947036262617615183116224893 : Int) * 1285698728875 + (1 : Int) * 281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000) * (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) = (44014720268220762497418958799376673182537019173936213841684664695972205964792687521141965904073717660190256336597114805477300153644561820900098953010188294015357 : Int) * 281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 * 1285698728875 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogUp - q11EdgeS001G025082P05LogDown) / q11EdgeS001G025082P05LogDown)) = N3.frac (44014720268220762497418958799376673182537019173936213841684664695972205964792687521141965904073717660190256336597114805477300153644561820900098953010188294015357) (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G025082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((44014720268220762497418958799376673182537019173936213841684664695972205964792687521141965904073717660190256336597114805477300153644561820900098953010188294015357 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000) * (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 : Int) = (911856975324980762577517957584621350318954209428903846693112723927092241264775243550054383395525768853140065452473029747015383905094443929983667221181139665435609673921236981 : Int) * 281358880395106576336878269768978020375822693393361579350842462157042636280829071891998785848956296221782421276114479570698321197480461248396328109242945896448000 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogUp - q11EdgeS001G025082P05LogDown) / q11EdgeS001G025082P05LogDown)) + ((q11EdgeS001G025082P05LogK : Rat) * L2.hi)) = N3.frac (911856975324980762577517957584621350318954209428903846693112723927092241264775243550054383395525768853140065452473029747015383905094443929983667221181139665435609673921236981) (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (934126829852 : Int) * 1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 ≤ (911856975324128708693961332697934834628704971714788502421726901744311251135033209560417526645509996360615195156856448074854443264464492255893899269893596734378456627850211339 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 178574436180643432973485081342541291481941197334581346121917443907204528242418645611563895364693882442939785673434953338632429852111256864030509932084762514201724849502552064 rfl
  have hInt114 : (911856975324128708693961332697934834628704971714788502421726901744311251135033209560417526645509996360615195156856448074854443264464492255893899269893596734378456627850211339 : Int) * 1099511627776 < ((934126829852 : Int)+1) * 1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 894724515521881043409259783193660263296435166012897823154672759023408555714601434542850418329139645014421135332250775004180379891695434299590736822534629485798275150497447935 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogK : Rat) * L2.lo))) = N3.frac (934126829852) 1099511627776 := root129_rdn_cert (934126829852 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((934126829854 : Int)-1) * 1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 < (911856975324980762577517957584621350318954209428903846693112723927092241264775243550054383395525768853140065452473029747015383905094443929983667221181139665435609673921236981 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42118636940325946020062634422043306893696345637164224362943097038244667200138445791124708600965285882236896602273052222170027346961568966692266335597860688111849794757984255 rfl
  have hInt118 : (911856975324980762577517957584621350318954209428903846693112723927092241264775243550054383395525768853140065452473029747015383905094443929983667221181139665435609673921236981 : Int) * 1099511627776 ≤ (934126829854 : Int) * 1073298951702524476382744864536201554778376363347479169276590202930613083957020080154414313693833527457360921005685728342812809743806691163621246754619392000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1031180314762198530362682230114158247884680017710314944913647105892368416756881634363289605092868241575124024403412676120642782396845122196928980419021531311888150205242015744 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogUp - q11EdgeS001G025082P05LogDown) / q11EdgeS001G025082P05LogDown)) + ((q11EdgeS001G025082P05LogK : Rat) * L2.hi))) = N3.frac (934126829854) 1099511627776 := root129_rup_cert (934126829854 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G025082P05LogPositive.lo = N3.frac (233531707463) (274877906944) := rfl
  have hBridge121 : q11EdgeS001G025082P05LogPositive.hi = N3.frac (467063414927) (549755813888) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (934126829852 : Int) * 274877906944 = (233531707463 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogK : Rat) * L2.lo))) = q11EdgeS001G025082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (934126829854 : Int) * 549755813888 = (467063414927 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G025082P05LogY * q11EdgeS001G025082P05LogP6) / ((1 : Rat) - (q11EdgeS001G025082P05LogY ^ 2))))) + ((q11EdgeS001G025082P05LogUp - q11EdgeS001G025082P05LogDown) / q11EdgeS001G025082P05LogDown)) + ((q11EdgeS001G025082P05LogK : Rat) * L2.hi))) = q11EdgeS001G025082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G025082P05LogValue : QI := ⟨((233531707463 : Rat) / 274877906944), ((467063414927 : Rat) / 549755813888)⟩
theorem q11EdgeS001G025082P05LogValue_exact : logI q11EdgeS001G025082P05LogArgument = q11EdgeS001G025082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G025082P05LogArgument q11EdgeS001G025082P05LogK q11EdgeS001G025082P05LogPositive q11EdgeS001G025082P05LogValue q11EdgeS001G025082P05LogK_exact q11EdgeS001G025082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05LogArgument = N3.frac (918168784751519336310106375187374234279529) (392602571824345306214365008408639006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (392602571824345306214365008408639006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 392602571824345306214365008408639006249999 rfl
  have hInt7 : (0 : Int) * 392602571824345306214365008408639006250000 < (918168784751519336310106375187374234279529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 918168784751519336310106375187374234279528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G025082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P05LogPositive.lo = N3.frac (233531707463) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G025082P05LogPositive.hi = N3.frac (467063414927) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G025082P05LogValue.lo = N3.frac (233531707463) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G025082P05LogValue.hi = N3.frac (467063414927) (549755813888) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (233531707463 : Int) * 274877906944 = (233531707463 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G025082P05LogPositive.lo = q11EdgeS001G025082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (467063414927 : Int) * 549755813888 = (467063414927 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G025082P05LogPositive.hi = q11EdgeS001G025082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G025082P05AtanMagnitude : Rat := ((73500394022766133729 : Rat) / 5535654212500000000)
def q11EdgeS001G025082P05AtanReduced : Rat := ((5535654212500000000 : Rat) / 73500394022766133729)
def q11EdgeS001G025082P05AtanRatio : Rat := ((5535654212500000000 : Rat) / 73500394022766133729)
def q11EdgeS001G025082P05AtanDown : Rat := ((82809299935 : Rat) / 1099511627776)
def q11EdgeS001G025082P05AtanUp : Rat := ((2587790623 : Rat) / 34359738368)
def q11EdgeS001G025082P05AtanIndex : Nat := 0
theorem q11EdgeS001G025082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G025082P05AtanArgument = q11EdgeS001G025082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G025082P05AtanArgument = N3.frac (73500394022766133729) (5535654212500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5535654212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5535654212499999999 rfl
  have hInt5 : (0 : Int) * 5535654212500000000 ≤ (73500394022766133729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73500394022766133729 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G025082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G025082P05AtanMagnitude = N3.frac (73500394022766133729) (5535654212500000000) := rfl
  have hInt8 : (5535654212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5535654212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (73500394022766133729 : Int) * 5535654212500000000 = (73500394022766133729 : Int) * 5535654212500000000 := rfl
  have hBridge11 : q11EdgeS001G025082P05AtanArgument = q11EdgeS001G025082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G025082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G025082P05AtanMagnitude = q11EdgeS001G025082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G025082P05AtanMagnitude = N3.frac (73500394022766133729) (5535654212500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (5535654212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5535654212499999999 rfl
  have hInt5 : (1 : Int) * 5535654212500000000 < (73500394022766133729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67964739810266133728 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (5535654212500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 5535654212500000000 * (73500394022766133729 : Int) = (5535654212500000000 : Int) * 1 * (73500394022766133729 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G025082P05AtanMagnitude) = N3.frac (5535654212500000000) (73500394022766133729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G025082P05AtanReduced = N3.frac (5535654212500000000) (73500394022766133729) := rfl
  have hInt14 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5535654212500000000 : Int) * 73500394022766133729 = (5535654212500000000 : Int) * 73500394022766133729 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G025082P05AtanMagnitude) = q11EdgeS001G025082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G025082P05AtanIndex_exact : atIdx q11EdgeS001G025082P05AtanReduced = q11EdgeS001G025082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G025082P05AtanReduced = N3.frac (5535654212500000000) (73500394022766133729) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (73500394022766133729 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 73500394022766133728 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (5535654212500000000 : Int) * 8 < (1 : Int) * 73500394022766133729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 29215160322766133728 rfl
  have hBridge13 : q11EdgeS001G025082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G025082P05AtanIndex]
theorem q11EdgeS001G025082P05AtanRatio_exact : (q11EdgeS001G025082P05AtanReduced - (q11EdgeS001G025082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G025082P05AtanReduced * ((q11EdgeS001G025082P05AtanIndex : Rat) / 4)) = q11EdgeS001G025082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G025082P05AtanReduced = N3.frac (5535654212500000000) (73500394022766133729) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G025082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G025082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G025082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((5535654212500000000 : Int) * 1 - (0 : Int) * 73500394022766133729) * (73500394022766133729 : Int) = (5535654212500000000 : Int) * 73500394022766133729 * 1 := rfl
  have hBridge16 : (q11EdgeS001G025082P05AtanReduced - ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (5535654212500000000) (73500394022766133729) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (5535654212500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 73500394022766133729 * 1 := rfl
  have hBridge22 : (q11EdgeS001G025082P05AtanReduced * ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G025082P05AtanReduced * ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5535654212500000000 : Int) * 1 * (73500394022766133729 : Int) = (5535654212500000000 : Int) * 73500394022766133729 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P05AtanReduced - ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P05AtanReduced * ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (5535654212500000000) (73500394022766133729) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G025082P05AtanRatio = N3.frac (5535654212500000000) (73500394022766133729) := rfl
  have hInt35 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (73500394022766133729 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (5535654212500000000 : Int) * 73500394022766133729 = (5535654212500000000 : Int) * 73500394022766133729 := rfl
  have hBridge38 : ((q11EdgeS001G025082P05AtanReduced - ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G025082P05AtanReduced * ((q11EdgeS001G025082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G025082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G025082P05AtanDown_exact : rdn q11EdgeS001G025082P05AtanRatio = q11EdgeS001G025082P05AtanDown := by
  have hBridge1 : q11EdgeS001G025082P05AtanRatio = N3.frac (5535654212500000000) (73500394022766133729) := rfl
  have hInt2 : 0 < (73500394022766133729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (82809299935 : Int) * 73500394022766133729 ≤ (5535654212500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19024420074918992385 rfl
  have hInt4 : (5535654212500000000 : Int) * 1099511627776 < ((82809299935 : Int)+1) * 73500394022766133729 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54475973947847141343 rfl
  have hBridge5 : (rdn q11EdgeS001G025082P05AtanRatio) = N3.frac (82809299935) 1099511627776 := root129_rdn_cert (82809299935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82809299935 : Int) * 1099511627776 = (82809299935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G025082P05AtanRatio) = q11EdgeS001G025082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G025082P05AtanUp_exact : rup q11EdgeS001G025082P05AtanRatio = q11EdgeS001G025082P05AtanUp := by
  have hBridge1 : q11EdgeS001G025082P05AtanRatio = N3.frac (5535654212500000000) (73500394022766133729) := rfl
  have hInt2 : 0 < (73500394022766133729 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((82809299936 : Int)-1) * 73500394022766133729 < (5535654212500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19024420074918992384 rfl
  have hInt4 : (5535654212500000000 : Int) * 1099511627776 ≤ (82809299936 : Int) * 73500394022766133729 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 54475973947847141344 rfl
  have hBridge5 : (rup q11EdgeS001G025082P05AtanRatio) = N3.frac (82809299936) 1099511627776 := root129_rup_cert (82809299936 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G025082P05AtanUp = N3.frac (2587790623) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (82809299936 : Int) * 34359738368 = (2587790623 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G025082P05AtanRatio) = q11EdgeS001G025082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G025082P05AtanH0 : Rat := ((1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS001G025082P05AtanH1 : Rat := ((491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS001G025082P05AtanH2 : Rat := ((1219485875041867303504649976756645471557525781444936119504212465598163125893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G025082P05AtanH3 : Rat := ((144053289664265208122672711638144757416456377636799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G025082P05AtanH4 : Rat := ((13236467594359397802729911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G025082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G025082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G025082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G025082P05AtanP1 : Rat := ((6857380155724791004225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G025082P05AtanP2 : Rat := ((47023662600128158923315394309555483967850625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G025082P05AtanP3 : Rat := ((322459130763616865095713614664075862040584103617761217108543890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G025082P05AtanP4 : Rat := ((2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G025082P05AtanP5 : Rat := ((15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G025082P05AtanP6 : Rat := ((103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G025082P05AtanH6_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 6 0 = q11EdgeS001G025082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G025082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G025082P05AtanH5_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 5 1 = q11EdgeS001G025082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-6857380155724791004225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH6)) = q11EdgeS001G025082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P05AtanDown ^ 2) 5 0 q11EdgeS001G025082P05AtanH6 q11EdgeS001G025082P05AtanH5 q11EdgeS001G025082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_578a8ef00de1afba : q11EdgeS001G025082P05AtanH4 = N3.frac (13236467594359397802729911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanH4_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 4 2 = q11EdgeS001G025082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH4 = N3.frac (13236467594359397802729911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_578a8ef00de1afba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-6857380155724791004225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-6857380155724791004225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH5) = N3.frac (-6857380155724791004225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-6857380155724791004225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13236467594359397802729911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH5)) = N3.frac (13236467594359397802729911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13236467594359397802729911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13236467594359397802729911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH5)) = q11EdgeS001G025082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P05AtanDown ^ 2) 4 1 q11EdgeS001G025082P05AtanH5 q11EdgeS001G025082P05AtanH4 q11EdgeS001G025082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f42133e17f2bf440 : q11EdgeS001G025082P05AtanH3 = N3.frac (144053289664265208122672711638144757416456377636799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanH3_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 3 3 = q11EdgeS001G025082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH3 = N3.frac (144053289664265208122672711638144757416456377636799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f42133e17f2bf440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P05AtanH4 = N3.frac (13236467594359397802729911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_578a8ef00de1afba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-6857380155724791004225 : Int) * (13236467594359397802729911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-90767490213454397070298114395323075640134873975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH4) = N3.frac (-90767490213454397070298114395323075640134873975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-90767490213454397070298114395323075640134873975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144053289664265208122672711638144757416456377636799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH4)) = N3.frac (144053289664265208122672711638144757416456377636799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144053289664265208122672711638144757416456377636799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144053289664265208122672711638144757416456377636799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH4)) = q11EdgeS001G025082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P05AtanDown ^ 2) 3 2 q11EdgeS001G025082P05AtanH4 q11EdgeS001G025082P05AtanH3 q11EdgeS001G025082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0b63b2918e4d51b1 : q11EdgeS001G025082P05AtanH2 = N3.frac (1219485875041867303504649976756645471557525781444936119504212465598163125893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanH2_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 2 4 = q11EdgeS001G025082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH2 = N3.frac (1219485875041867303504649976756645471557525781444936119504212465598163125893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b63b2918e4d51b1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P05AtanH3 = N3.frac (144053289664265208122672711638144757416456377636799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f42133e17f2bf440
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6857380155724791004225 : Int) * (144053289664265208122672711638144757416456377636799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-987828169910607379315038251639411982184111817973563694812126379524475775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH3) = N3.frac (-987828169910607379315038251639411982184111817973563694812126379524475775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-987828169910607379315038251639411982184111817973563694812126379524475775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219485875041867303504649976756645471557525781444936119504212465598163125893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH3)) = N3.frac (1219485875041867303504649976756645471557525781444936119504212465598163125893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219485875041867303504649976756645471557525781444936119504212465598163125893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219485875041867303504649976756645471557525781444936119504212465598163125893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH3)) = q11EdgeS001G025082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P05AtanDown ^ 2) 2 3 q11EdgeS001G025082P05AtanH3 q11EdgeS001G025082P05AtanH2 q11EdgeS001G025082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc893ef35657e7ec : q11EdgeS001G025082P05AtanH1 = N3.frac (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanH1_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 1 5 = q11EdgeS001G025082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH1 = N3.frac (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc893ef35657e7ec
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P05AtanH2 = N3.frac (1219485875041867303504649976756645471557525781444936119504212465598163125893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_0b63b2918e4d51b1
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6857380155724791004225 : Int) * (1219485875041867303504649976756645471557525781444936119504212465598163125893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1672495647939756606641189313531712007927953242870769991424139624418579357202016154149270513979585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH2) = N3.frac (-1672495647939756606641189313531712007927953242870769991424139624418579357202016154149270513979585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1672495647939756606641189313531712007927953242870769991424139624418579357202016154149270513979585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH2)) = N3.frac (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH2)) = q11EdgeS001G025082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P05AtanDown ^ 2) 1 4 q11EdgeS001G025082P05AtanH2 q11EdgeS001G025082P05AtanH1 q11EdgeS001G025082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_ff83628c70c546bf : q11EdgeS001G025082P05AtanH0 = N3.frac (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanH0_exact : hsum (-q11EdgeS001G025082P05AtanDown ^ 2) 0 6 = q11EdgeS001G025082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge8 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (-6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G025082P05AtanH0 = N3.frac (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff83628c70c546bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G025082P05AtanH1 = N3.frac (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc893ef35657e7ec
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-6857380155724791004225 : Int) * (491740509649790472426608824811634826465296791421516019866342471782514177298125950901154971568369471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3372051612638468283333486988782095254856466916016844263213113579745911605811337590759292873776707191698637837131922014975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH1) = N3.frac (-3372051612638468283333486988782095254856466916016844263213113579745911605811337590759292873776707191698637837131922014975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3372051612638468283333486988782095254856466916016844263213113579745911605811337590759292873776707191698637837131922014975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH1)) = N3.frac (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G025082P05AtanDown ^ 2)) * q11EdgeS001G025082P05AtanH1)) = q11EdgeS001G025082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G025082P05AtanDown ^ 2) 0 5 q11EdgeS001G025082P05AtanH1 q11EdgeS001G025082P05AtanH0 q11EdgeS001G025082P05AtanH1_exact hBridge33
theorem q11EdgeS001G025082P05AtanP0_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G025082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G025082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_845b5f3d653a8892 : q11EdgeS001G025082P05AtanP1 = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanP1_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G025082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP1 = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_845b5f3d653a8892
  have hBridge2 : q11EdgeS001G025082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge10 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (6857380155724791004225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05AtanP0 * (q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (6857380155724791004225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (6857380155724791004225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P05AtanP0 * (q11EdgeS001G025082P05AtanDown ^ 2)) = q11EdgeS001G025082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05AtanDown ^ 2) 0 q11EdgeS001G025082P05AtanP0 q11EdgeS001G025082P05AtanP1 q11EdgeS001G025082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_800e8661a1553077 : q11EdgeS001G025082P05AtanP2 = N3.frac (47023662600128158923315394309555483967850625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanP2_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G025082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP2 = N3.frac (47023662600128158923315394309555483967850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_800e8661a1553077
  have hBridge2 : q11EdgeS001G025082P05AtanP1 = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_845b5f3d653a8892
  have hBridge3 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge10 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (6857380155724791004225 : Int) * (6857380155724791004225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (47023662600128158923315394309555483967850625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05AtanP1 * (q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (47023662600128158923315394309555483967850625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (47023662600128158923315394309555483967850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (47023662600128158923315394309555483967850625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P05AtanP1 * (q11EdgeS001G025082P05AtanDown ^ 2)) = q11EdgeS001G025082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05AtanDown ^ 2) 1 q11EdgeS001G025082P05AtanP1 q11EdgeS001G025082P05AtanP2 q11EdgeS001G025082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_6a0b13477d80db46 : q11EdgeS001G025082P05AtanP3 = N3.frac (322459130763616865095713614664075862040584103617761217108543890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanP3_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G025082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP3 = N3.frac (322459130763616865095713614664075862040584103617761217108543890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a0b13477d80db46
  have hBridge2 : q11EdgeS001G025082P05AtanP2 = N3.frac (47023662600128158923315394309555483967850625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_800e8661a1553077
  have hBridge3 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge10 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (47023662600128158923315394309555483967850625 : Int) * (6857380155724791004225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (322459130763616865095713614664075862040584103617761217108543890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05AtanP2 * (q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (322459130763616865095713614664075862040584103617761217108543890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (322459130763616865095713614664075862040584103617761217108543890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (322459130763616865095713614664075862040584103617761217108543890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P05AtanP2 * (q11EdgeS001G025082P05AtanDown ^ 2)) = q11EdgeS001G025082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05AtanDown ^ 2) 2 q11EdgeS001G025082P05AtanP2 q11EdgeS001G025082P05AtanP3 q11EdgeS001G025082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e20a5e5c15c11e92 : q11EdgeS001G025082P05AtanP4 = N3.frac (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanP4_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G025082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP4 = N3.frac (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e20a5e5c15c11e92
  have hBridge2 : q11EdgeS001G025082P05AtanP3 = N3.frac (322459130763616865095713614664075862040584103617761217108543890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_6a0b13477d80db46
  have hBridge3 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge10 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (322459130763616865095713614664075862040584103617761217108543890625 : Int) * (6857380155724791004225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05AtanP3 * (q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P05AtanP3 * (q11EdgeS001G025082P05AtanDown ^ 2)) = q11EdgeS001G025082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05AtanDown ^ 2) 3 q11EdgeS001G025082P05AtanP3 q11EdgeS001G025082P05AtanP4 q11EdgeS001G025082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6b8df14a7785d911 : q11EdgeS001G025082P05AtanP5 = N3.frac (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanP5_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G025082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP5 = N3.frac (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b8df14a7785d911
  have hBridge2 : q11EdgeS001G025082P05AtanP4 = N3.frac (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_e20a5e5c15c11e92
  have hBridge3 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge10 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2211224844330691763938341175506619429286999466836876985895463964612725324188582312890625 : Int) * (6857380155724791004225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05AtanP4 * (q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P05AtanP4 * (q11EdgeS001G025082P05AtanDown ^ 2)) = q11EdgeS001G025082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05AtanDown ^ 2) 4 q11EdgeS001G025082P05AtanP4 q11EdgeS001G025082P05AtanP5 q11EdgeS001G025082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_500632836ff35c33 : q11EdgeS001G025082P05AtanP6 = N3.frac (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanP6_exact : (q11EdgeS001G025082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G025082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G025082P05AtanP6 = N3.frac (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_500632836ff35c33
  have hBridge2 : q11EdgeS001G025082P05AtanP5 = N3.frac (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6b8df14a7785d911
  have hBridge3 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (82809299935 : Int) * (82809299935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (6857380155724791004225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G025082P05AtanDown ^ 2) = (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanDown) := pow_two q11EdgeS001G025082P05AtanDown
  have hBridge10 : (q11EdgeS001G025082P05AtanDown ^ 2) = N3.frac (6857380155724791004225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15163209367358925834942436802112271087106205612670601584561509150322889386340682880932903818385944256337890625 : Int) * (6857380155724791004225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G025082P05AtanP5 * (q11EdgeS001G025082P05AtanDown ^ 2)) = N3.frac (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G025082P05AtanP5 * (q11EdgeS001G025082P05AtanDown ^ 2)) = q11EdgeS001G025082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G025082P05AtanDown ^ 2) 5 q11EdgeS001G025082P05AtanP5 q11EdgeS001G025082P05AtanP6 q11EdgeS001G025082P05AtanP5_exact hBridge19
def q11EdgeS001G025082P05AtanSeries : QI := ⟨((2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Rat) / (9009 * 2 ^ 520)), ((2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G025082P05AtanShifted : QI := ⟨((2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Rat) / (9009 * 2 ^ 520)), ((2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS001G025082P05AtanPositive : QI := ⟨((4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557 : Rat) / (859165191650390625 * 2 ^ 520)), ((4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G025082P05AtanValue : QI := ⟨((1644455568357 : Rat) / 1099511627776), ((1644455568359 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_397e500f260af035 : q11EdgeS001G025082P05AtanSeries.lo = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9bf800e3d135fd9d : q11EdgeS001G025082P05AtanSeries.hi = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanSeries_exact : atser q11EdgeS001G025082P05AtanRatio = q11EdgeS001G025082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G025082P05AtanRatio q11EdgeS001G025082P05AtanDown q11EdgeS001G025082P05AtanUp q11EdgeS001G025082P05AtanH0 q11EdgeS001G025082P05AtanP6 q11EdgeS001G025082P05AtanSeries
    q11EdgeS001G025082P05AtanDown_exact q11EdgeS001G025082P05AtanUp_exact q11EdgeS001G025082P05AtanH0_exact q11EdgeS001G025082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05AtanDown = N3.frac (82809299935) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G025082P05AtanUp = N3.frac (2587790623) (34359738368) := rfl
  have hBridge6 : q11EdgeS001G025082P05AtanH0 = N3.frac (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ff83628c70c546bf
  have hBridge7 : q11EdgeS001G025082P05AtanP6 = N3.frac (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_500632836ff35c33
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (82809299935 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82809299935 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G025082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (82809299935 : Int) * (1786127113901589184348218499209305133655629647514635050128433820502922890451859610287584936949358809993382260339982090894593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (147907935897112606839843633183938909155824298482317741168149236513824494179605190146816832650627517602676666961601832037418784206751455 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanH0) = N3.frac (147907935897112606839843633183938909155824298482317741168149236513824494179605190146816832650627517602676666961601832037418784206751455) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (82809299935 : Int) * (103979891012827360527293074486071575199573921308096139073120503930884305993496780338186980073967123737720969702611557442011962890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) = N3.frac (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) / (13 : Rat)) = N3.frac (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((147907935897112606839843633183938909155824298482317741168149236513824494179605190146816832650627517602676666961601832037418784206751455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanH0) - ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) / (13 : Rat))) = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((147907935897112606839843633183938909155824298482317741168149236513824494179605190146816832650627517602676666961601832037418784206751455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (8610501982089831830278991958765397050579424333806220724321508706410945004799793042481736367057012034926194053442608213013050004867855224609375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2324526394215029543994124113149744439914234908043715067625633376420131169580912799397020763455235966806198140509032828738572168422378639901939570180826765615915 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanH0) + ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) / (13 : Rat))) = N3.frac (2324526394215029543994124113149744439914234908043715067625633376420131169580912799397020763455235966806198140509032828738572168422378639901939570180826765615915) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((2587790623 : Int) * 1099511627776 - (82809299935 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G025082P05AtanUp - q11EdgeS001G025082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((2324526394215029543994124113149744439914234908043715067625633376420131169580912799397020763455235966806198140509032828738572168422378639901939570180826765615915 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanH0) + ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P05AtanUp - q11EdgeS001G025082P05AtanDown)) = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G025082P05AtanSeries.lo = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_397e500f260af035
  have hBridge52 : q11EdgeS001G025082P05AtanSeries.hi = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf800e3d135fd9d
  have hInt53 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanH0) - ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) / (13 : Rat))) = q11EdgeS001G025082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanH0) + ((q11EdgeS001G025082P05AtanDown * q11EdgeS001G025082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G025082P05AtanUp - q11EdgeS001G025082P05AtanDown)) = q11EdgeS001G025082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_efa23cc7cebeb0b1 : q11EdgeS001G025082P05AtanShifted.lo = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a62911313833044c : q11EdgeS001G025082P05AtanShifted.hi = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanShifted_exact : atanS q11EdgeS001G025082P05AtanReduced = q11EdgeS001G025082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G025082P05AtanReduced q11EdgeS001G025082P05AtanRatio q11EdgeS001G025082P05AtanIndex q11EdgeS001G025082P05AtanSeries q11EdgeS001G025082P05AtanShifted
    q11EdgeS001G025082P05AtanIndex_exact q11EdgeS001G025082P05AtanRatio_exact q11EdgeS001G025082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05AtanSeries.lo = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_397e500f260af035
  have hBridge5 : q11EdgeS001G025082P05AtanSeries.hi = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9bf800e3d135fd9d
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G025082P05AtanSeries.lo) = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * 1) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * 1 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G025082P05AtanSeries.hi) = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G025082P05AtanShifted.lo = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa23cc7cebeb0b1
  have hBridge17 : q11EdgeS001G025082P05AtanShifted.hi = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a62911313833044c
  have hInt18 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G025082P05AtanSeries.lo) = q11EdgeS001G025082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G025082P05AtanSeries.hi) = q11EdgeS001G025082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G025082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_eee505fbdecc14a9 : q11EdgeS001G025082P05AtanPositive.lo = N3.frac (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_eaf0c086513e3838 : q11EdgeS001G025082P05AtanPositive.hi = N3.frac (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G025082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G025082P05AtanPositive_exact : atanP q11EdgeS001G025082P05AtanMagnitude = q11EdgeS001G025082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G025082P05AtanMagnitude q11EdgeS001G025082P05AtanReduced q11EdgeS001G025082P05AtanShifted q11EdgeS001G025082P05AtanPositive
    q11EdgeS001G025082P05AtanReduced_exact q11EdgeS001G025082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05AtanMagnitude = N3.frac (73500394022766133729) (5535654212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5535654212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5535654212499999999 rfl
  have hInt7 : (1 : Int) * 5535654212500000000 < (73500394022766133729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67964739810266133728 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G025082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G025082P05AtanShifted.lo = N3.frac (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_efa23cc7cebeb0b1
  have hBridge24 : q11EdgeS001G025082P05AtanShifted.hi = N3.frac (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a62911313833044c
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2324526394243153376683920887162261249357441543292204188292902101518221314630177773392048031926899804488697139677211709561044920688043730714834278343151133811499 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557 : Int) * 100000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P05AtanShifted.hi) = N3.frac (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) - (2324526394215017609838376936642827673231380059203402964543506720998207259969845713827244110942079087119593399490352421033614096967395403814632823333485457022165 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499 : Int) * 200000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P05AtanShifted.lo) = N3.frac (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G025082P05AtanPositive.lo = N3.frac (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eee505fbdecc14a9
  have hBridge46 : q11EdgeS001G025082P05AtanPositive.hi = N3.frac (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaf0c086513e3838
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G025082P05AtanShifted.hi) = q11EdgeS001G025082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G025082P05AtanShifted.lo) = q11EdgeS001G025082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G025082P05AtanValue_exact : atanI q11EdgeS001G025082P05AtanArgument = q11EdgeS001G025082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G025082P05AtanArgument q11EdgeS001G025082P05AtanMagnitude q11EdgeS001G025082P05AtanPositive q11EdgeS001G025082P05AtanValue
    q11EdgeS001G025082P05AtanMagnitude_exact q11EdgeS001G025082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05AtanArgument = N3.frac (73500394022766133729) (5535654212500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5535654212500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5535654212499999999 rfl
  have hInt7 : (0 : Int) * 5535654212500000000 ≤ (73500394022766133729 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 73500394022766133729 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G025082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G025082P05AtanPositive.lo = N3.frac (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eee505fbdecc14a9
  have hBridge10 : q11EdgeS001G025082P05AtanPositive.hi = N3.frac (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eaf0c086513e3838
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1644455568357 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 451369754881730727985311933138520127435391726146691081784107405639522765631620685352556588173198387235044239051034946592088749202294283627281356518660388800112748749737951232 rfl
  have hInt13 : (4410590483692286937809252759619037137545493349200321527141053808253089055586107031515063776827222285695675863200935163792377099892784533751713200690207019188775890959368655557 : Int) * 1099511627776 < ((1644455568357 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2497627843771903482709570664733463948796581093133505987061389787878284171549350621141781438003208667942189574679483921380115077219893866974462313986608449599887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G025082P05AtanPositive.lo) = N3.frac (1644455568357) 1099511627776 := root129_rdn_cert (1644455568357 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1644455568359 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 452621158023691613292849972358697291490506332913935600866822729114833578937050909623929105081018695519408050839901413549094823216663529404636614877971474105878453218101428223 rfl
  have hInt17 : (4410590483694970173645296723606361397630765312781035934345237981557407641052817967377062365134878995920116827870511512930818851362774592128534960389493412821626795286016093499 : Int) * 1099511627776 ≤ (1644455568359 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2496376440629942597402032625513286784741466486366261467978674464402973358243920396870408921095388359657825762890617454423109003205524621197107055627297364294121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G025082P05AtanPositive.hi) = N3.frac (1644455568359) 1099511627776 := root129_rup_cert (1644455568359 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G025082P05AtanValue.lo = N3.frac (1644455568357) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G025082P05AtanValue.hi = N3.frac (1644455568359) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1644455568357 : Int) * 1099511627776 = (1644455568357 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G025082P05AtanPositive.lo) = q11EdgeS001G025082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1644455568359 : Int) * 1099511627776 = (1644455568359 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G025082P05AtanPositive.hi) = q11EdgeS001G025082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G025082P05 : EV := ⟨⟨((-775585997255 : Rat) / 1099511627776), ((-193896499313 : Rat) / 274877906944)⟩, ⟨((233531707463 : Rat) / 549755813888), ((467063414927 : Rat) / 1099511627776)⟩, ⟨((1644455568357 : Rat) / 1099511627776), ((1644455568359 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G025082P05AtU_exact : edge q11EdgeS001G025082P05U q11EdgeS001G025082Y = q11EdgeS001G025082P05 := by
  refine q11Edge082_exact q11EdgeS001G025082P05U q11EdgeS001G025082Y q11EdgeS001G025082P05LogArgument q11EdgeS001G025082P05AtanArgument q11EdgeS001G025082P05LogValue q11EdgeS001G025082P05AtanValue q11EdgeS001G025082P05
    q11EdgeS001G025082P05LogArgument_exact q11EdgeS001G025082P05AtanArgument_exact q11EdgeS001G025082P05LogValue_exact q11EdgeS001G025082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G025082P05U = N3.frac (955505122295959738477) (626580060187319802500) := rfl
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
  have hInt17 : 0 < (626580060187319802500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 626580060187319802499 rfl
  have hInt18 : (0 : Int) * 626580060187319802500 ≤ (955505122295959738477 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 955505122295959738477 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G025082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250632024074927921 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250632024074927920 rfl
  have hInt22 : (0 : Int) * 250632024074927921 ≤ (28785401905000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 28785401905000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G025082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G025082P05LogValue.lo = N3.frac (233531707463) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G025082P05LogValue.hi = N3.frac (467063414927) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (233531707463 : Int) * (549755813888 : Int) = (233531707463 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) = N3.frac (233531707463) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (467063414927 : Int) * (1099511627776 : Int) = (467063414927 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) = N3.frac (467063414927) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G025082P05AtanValue.lo = N3.frac (1644455568357) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G025082P05AtanValue.hi = N3.frac (1644455568359) (1099511627776) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((233531707463 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-316224106425 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) - (1 : Rat)) = N3.frac (-316224106425) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (13778641238170880950429076684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (955505122295959738477 : Int) * (-316224106425 : Int) * (13778641238170880950429076684800 : Int) = (-12086150139302008507506640616589 : Int) * 626580060187319802500 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) - (1 : Rat))) = N3.frac (-12086150139302008507506640616589) (13778641238170880950429076684800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (28785401905000000 : Int) * (1644455568357 : Int) * (4305825386928400297009086464 : Int) = (739629913282366336251328125 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.lo) = N3.frac (739629913282366336251328125) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (13778641238170880950429076684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (13778641238170880950429076684800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-12086150139302008507506640616589 : Int) * 4305825386928400297009086464 + (739629913282366336251328125 : Int) * 13778641238170880950429076684800) * (13778641238170880950429076684800 : Int) = (-9719334416798436231502390616589 : Int) * 13778641238170880950429076684800 * 4305825386928400297009086464 := rfl
  have hBridge57 : ((q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.lo)) = N3.frac (-9719334416798436231502390616589) (13778641238170880950429076684800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((467063414927 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-632448212849 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) - (1 : Rat)) = N3.frac (-632448212849) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (626580060187319802500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (955505122295959738477 : Int) * (-632448212849 : Int) * (688932061908544047521453834240000 : Int) = (-604307506964144920253036071090973 : Int) * 626580060187319802500 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) - (1 : Rat))) = N3.frac (-604307506964144920253036071090973) (688932061908544047521453834240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250632024074927921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (28785401905000000 : Int) * (1644455568359 : Int) * (4305825386928400297009086464 : Int) = (739629913283265880060859375 : Int) * 250632024074927921 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.hi) = N3.frac (739629913283265880060859375) (4305825386928400297009086464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4305825386928400297009086464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (688932061908544047521453834240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-604307506964144920253036071090973 : Int) * 4305825386928400297009086464 + (739629913283265880060859375 : Int) * 688932061908544047521453834240000) * (688932061908544047521453834240000 : Int) = (-485966720838822379443298571090973 : Int) * 688932061908544047521453834240000 * 4305825386928400297009086464 := rfl
  have hBridge77 : ((q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.hi)) = N3.frac (-485966720838822379443298571090973) (688932061908544047521453834240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (13778641238170880950429076684800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-775585997255 : Int) * 13778641238170880950429076684800 ≤ (-9719334416798436231502390616589 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12282414649888983848317601447936 rfl
  have hInt80 : (-9719334416798436231502390616589 : Int) * 1099511627776 < ((-775585997255 : Int)+1) * 13778641238170880950429076684800 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1496226588281897102111475236863 rfl
  have hBridge81 : (rdn ((q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.lo))) = N3.frac (-775585997255) 1099511627776 := root129_rdn_cert (-775585997255 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (688932061908544047521453834240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-775585997252 : Int)-1) * 688932061908544047521453834240000 < (-485966720838822379443298571090973 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 445095021565062346420377933053951 rfl
  have hInt84 : (-485966720838822379443298571090973 : Int) * 1099511627776 ≤ (-775585997252 : Int) * 688932061908544047521453834240000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 243837040343481701101075901186048 rfl
  have hBridge85 : (rup ((q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.hi))) = N3.frac (-775585997252) 1099511627776 := root129_rup_cert (-775585997252 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G025082P05.g.lo = N3.frac (-775585997255) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-775585997255 : Int) * 1099511627776 = (-775585997255 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.lo))) = q11EdgeS001G025082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G025082P05.g.hi = N3.frac (-193896499313) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-775585997252 : Int) * 274877906944 = (-193896499313 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G025082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G025082Y * q11EdgeS001G025082P05AtanValue.hi))) = q11EdgeS001G025082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G025082P05.l.lo = N3.frac (233531707463) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (233531707463 : Int) * 549755813888 = (233531707463 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.lo) = q11EdgeS001G025082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G025082P05.l.hi = N3.frac (467063414927) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (467063414927 : Int) * 1099511627776 = (467063414927 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G025082P05LogValue.hi) = q11EdgeS001G025082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G025082P05.a.lo = N3.frac (1644455568357) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1644455568357 : Int) * 1099511627776 = (1644455568357 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G025082P05AtanValue.lo = q11EdgeS001G025082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G025082P05.a.hi = N3.frac (1644455568359) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1644455568359 : Int) * 1099511627776 = (1644455568359 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G025082P05AtanValue.hi = q11EdgeS001G025082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G025082P05_exact : edge (q11EdgeS001G025082X - pinnedEdge 5) q11EdgeS001G025082Y = q11EdgeS001G025082P05 := by
  rw [q11EdgeS001G025082P05U_exact]
  exact q11EdgeS001G025082P05AtU_exact

end Li2Lean.P0.Q11Data
end
